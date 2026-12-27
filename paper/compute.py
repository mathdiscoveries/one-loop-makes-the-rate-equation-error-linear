"""Mean total count and rate equation for a star with two leaves.

The hub 0 reacts with the leaves 1 and 2, and leaf 1 may also react with
itself. A network is a tuple (k, c1, c2, loop) of three synthesis rates, the
two pair rates and the rate of the loop. The stationary mean is estimated from
PATHS independent runs with fixed seeds. A run draws the sequence of visited
states and no holding times. Each visited state is weighted by its expected
holding time, the reciprocal of its exit rate, and the sum of these weights is
the clock of the run. The part up to BURN is left out, and the next SPAN is
used. A state at an end of the used part counts only with the share of its
weight inside. The unit of time is the mean time to dilution, so the number of
simulated events grows with K. The standard error is the usual one for the mean
of independent values. It measures the spread between the runs and no bias from
their finite length. The estimates are no proof.
Standard library only. The program prints the numbers. If the helper module of
the build, which is in the same folder, can be imported, the program also
writes them to numbers.json.
"""
import math
import random

PATHS, BURN, SPAN = 40, 12.0, 25.0


def path(network, seed, burn=BURN, span=SPAN):
    """Weighted average of N0 + N1 + N2 over one run after the time burn."""
    (k0, k1, k2), c1, c2, loop = network
    draw = random.Random(seed).random
    K = k0 + k1 + k2
    hub, one, two = 0, 0, int(k2 / 2)
    clock = area = 0.0
    start, end = burn, burn + span
    while clock < end:
        r1 = c1 * hub * one
        r2 = c2 * hub * two
        total = hub + one + two
        rate = K + total + r1 + r2 + loop * one * (one - 1)
        hold = 1.0 / rate
        before, clock = clock, clock + hold
        if clock > start:
            area += total * (min(clock, end) - max(before, start))
        u = draw() * rate
        if u < K:
            if u < k0:
                hub += 1
            elif u < k0 + k1:
                one += 1
            else:
                two += 1
            continue
        u -= K
        if u < total:
            if u < hub:
                hub -= 1
            elif u < hub + one:
                one -= 1
            else:
                two -= 1
            continue
        u -= total
        if u < r1:
            hub -= 1
            one -= 1
        elif u < r1 + r2:
            hub -= 1
            two -= 1
        elif one > 1:
            one -= 2
    return area / span


def simulate(network, seed, span=SPAN):
    """Estimate of E[T] and its standard error from independent runs."""
    means = [path(network, f'{seed}/{i}', span=span) for i in range(PATHS)]
    mean = math.fsum(means) / PATHS
    spread = math.fsum((m - mean)**2 for m in means) / (PATHS - 1)
    return mean, math.sqrt(spread / PATHS)


def steady(network):
    """Total of the positive root of the rate equation.

    For a hub count x the leaves are explicit, and the equation of the hub is
    increasing in x, so bisection finds the root."""
    (k0, k1, k2), c1, c2, loop = network

    def leaves(x):
        p = 1 + c1 * x
        return (2 * k1 / (p + math.sqrt(p * p + 8 * loop * k1)),
                k2 / (1 + c2 * x))

    low, high = 0.0, k0
    for _ in range(200):
        x = (low + high) / 2
        y, z = leaves(x)
        if x * (1 + c1 * y + c2 * z) < k0:
            low = x
        else:
            high = x
    y, z = leaves(x)
    return x + y + z


def looped(K, loop):
    """Star with synthesis and pair rates chosen for a large error."""
    return (0.35 * K, 0.3 * K, 0.35 * K), K, 400 / K, loop


def with_loop(K):
    """The same star with a loop on leaf 1 whose rate grows with K."""
    return looped(K, float(K)**4)


def balanced(K):
    """A star without a loop, with rates close to its worst case."""
    return (K / 2, K / 4, K / 4), 100 * K, 100 * K, 0.0


TOTALS = (30, 100, 300, 1000, 3000, 10000)
LOOPS = (('A', 0.0), ('B', 1e3), ('C', 1e6), ('D', 1e9), ('E', 1e12))


def curve(family):
    """Points (K, error / K, standard error / K) of a family of networks."""
    points = []
    for K in TOTALS:
        mean, error = simulate(family(K), seed=f'{family.__name__}{K}')
        points.append((K, (mean - steady(family(K))) / K, error / K))
    return points


def proved(K):
    """Proved lower bound for the undercount of balanced(K).

    With k = K / 2 and V = N0 - N1 - N2, the test function h of the proof of
    the lower bound for stars is convex, so the dilution terms are at least
    -V h'(V). The births cost at most 1/3. So E|V| >= sqrt(K / pi) - 1/3, and
    the total count is at least |V|."""
    return math.sqrt(K / math.pi) - 1 / 3 - steady(balanced(K))


class NoFile:
    """Stands in for the helper module of the build and writes no file."""

    def emit(self, key, text, auxiliary=False):
        pass

    def check(self, name, holds):
        if not holds:
            raise AssertionError(name)

    def save(self):
        pass


if __name__ == '__main__':
    try:
        from ouropen_emit import Emitter
    except ImportError:
        Emitter = NoFile

    out = Emitter()

    def emit(key, text, auxiliary=False):
        print(key, text)
        out.emit(key, text, auxiliary=auxiliary)

    emit('paths', str(PATHS))
    for name, loop in LOOPS:
        mean, error = simulate(looped(1000, loop), seed=name, span=60.0)
        ode = steady(looped(1000, loop))
        out.check(f'standard error {name}', error < 1)
        emit(f'ode{name}', f'{ode:.0f}')
        emit(f'mean{name}', f'{mean:.0f}')
        emit(f'gap{name}', f'{round(mean - ode)}', auxiliary=True)
        emit(f'share{name}', f'{round((mean - ode) / 10)}', auxiliary=True)
        emit(f'se{name}', f'{error:.2f}', auxiliary=True)
    for name, family in (('withLoop', with_loop), ('balanced', balanced)):
        for K, value, error in curve(family):
            out.check(f'standard error {name} {K}', error < 0.004)
            if family is balanced:
                out.check(f'proved bound {K}',
                          (value + 3 * error) * K >= proved(K))
            emit(f'{name}.K{K}', f'{value:.3f}', auxiliary=True)
    out.save()
