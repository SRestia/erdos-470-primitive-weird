"""Check the 138-digit family using only Python's standard library."""

from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_fixed_core_population as population


CORE_PRIMES = (
    599, 1699, 124853, 1880509, 3106261056995265157,
    9058624929660165853065585137293,
)

# Each triplet supplies a prime factor of n-1, its multiplicity, and a
# Pocklington witness. The existing verifier tries all divisors of the leaves.
CERTIFICATES = {
    124853: [(7, 4, 2)],
    125897: [(15737, 1, 2)],
    1408601: [(7043, 1, 2)],
    1880509: [(367, 1, 2), (61, 1, 2)],
    42978391: [(173, 1, 2), (13, 2, 2)],
    197204141: [(1408601, 1, 2)],
    463300961: [(125897, 1, 2)],
    6231386353037: [(5849, 1, 2), (5393, 1, 2)],
    523436453655109: [(6231386353037, 1, 2)],
    2093745814620437: [(523436453655109, 1, 2)],
    3106261056995265157: [(463300961, 1, 2), (42978391, 1, 2)],
    9058624929660165853065585137293: [(2093745814620437, 1, 2), (197204141, 1, 2)],
}

EXCLUSION_FACTORS = {
    22: (11, 61, 353, 1049, 85884018923, 5244456466895294536275893,
         5004167714986973178537464344160048344160220241633),
    34: (17, 688757, 11972201275106803450899079349692006409,
         3995107387353849195637085956530847052226168099823),
}

# All multiplicities and witnesses in this auxiliary certificate are 1 and 2.
EXCLUSION_CERTIFICATES = {
    151667: (75833,), 495791: (1153,), 688757: (421, 409),
    2974747: (495791,), 4376587: (17791,), 6768917: (21977,),
    10988413: (19483,), 11343047: (2333, 17), 20930047: (151667,),
    125580283: (20930047,), 552825983: (30553,), 3303231497: (6768917,),
    9732334327: (11343047,), 85884018923: (3303231497,),
    110438796359: (4376587,), 2553729158027: (10988413,),
    27981839955529: (552825983,), 45294283957859: (9732334327,),
    99335297885028742877: (110438796359,),
    480734725552692118069: (125580283, 2974747),
    3785290838166401027594747: (2553729158027,),
    5244456466895294536275893: (27981839955529,),
    34444271958642263581328700733: (480734725552692118069,),
    11972201275106803450899079349692006409: (3785290838166401027594747,),
    7235232711706543943824022783634953931597953: (99335297885028742877, 45294283957859),
    3995107387353849195637085956530847052226168099823: (7235232711706543943824022783634953931597953,),
    5004167714986973178537464344160048344160220241633: (34444271958642263581328700733,),
}


def verify_old_exclusions():
    seed = (617, 1627, 32119, 7125691444783, 466073798132661672253)
    B = 441 * prod(p + 1 for p in seed)
    assert 442 * prod(seed) - B == 38 and B % 2 == 0
    a, b = 19, B // 2
    # Any allowed final Q is coprime to 7 and has j(Q) == Q modulo 7.
    assert 442 % 7 == 1 and 441 % 7 == 0 and 14 % 7 == 0
    for target, factors in EXCLUSION_FACTORS.items():
        value = b * (b + a) + a * (target // 2)
        assert len(set(factors)) == len(factors) and prod(factors) == value
        divisors = [1]
        for p in factors:
            population.prime_proof(p)
            divisors += [p * d for d in divisors]
        assert not any((x + b) % a == (value // x + b) % a == 0 for x in divisors)
    print("Previous j=38 seed: final open cells 14, 22, 34 excluded.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all certificate checks are enabled.")
    Q = prod(CORE_PRIMES)
    assert 442 * Q - 441 * prod(p + 1 for p in CORE_PRIMES) == 34
    population.proof_data = {str(n): cert for n, cert in CERTIFICATES.items()}
    population.proof_data.update({str(n): [(q, 1, 2) for q in factors]
                                  for n, factors in EXCLUSION_CERTIFICATES.items()})
    lower = population.verify((13, 17, *CORE_PRIMES), 13 * Q)
    assert lower == 594494141215551133200165737836403953863872793430107051465604529
    verify_old_exclusions()


if __name__ == "__main__":
    main()
