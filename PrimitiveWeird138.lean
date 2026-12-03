import PrimitiveWeirdGap
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! An explicit 138-digit primitive weird number. The Lucas certificates use
binary powering to enable direct kernel verification. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Erdos470.Gap.Explicit

private theorem pow_binary {M : Type*} [Monoid M] (a : M) (j : ℕ) :
    a ^ j = npowBinRec j a := by
  induction j with
  | zero => simp [npowBinRec_zero]
  | succ j ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem factor_step {q p e k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q ∣ p^e * k) : q = p ∨ q ∣ k := by
  exact (hq.dvd_mul.mp h).imp_left fun hh =>
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hh)

private theorem pr13 : Nat.Prime 13 := by decide +kernel

private theorem pr17 : Nat.Prime 17 := by decide +kernel

private theorem pr599 : Nat.Prime 599 := by decide +kernel

private theorem pr1699 : Nat.Prime 1699 := by decide +kernel

private theorem pr2 : Nat.Prime 2 := by decide +kernel

private theorem pr7 : Nat.Prime 7 := by decide +kernel

private theorem pr124853 : Nat.Prime 124853 := by
  apply lucas_primality _ (2 : ZMod 124853)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (7^4 * (13^1 * 1))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 4) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr13 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr3 : Nat.Prime 3 := by decide +kernel

private theorem pr61 : Nat.Prime 61 := by decide +kernel

private theorem pr367 : Nat.Prime 367 := by decide +kernel

private theorem pr1880509 : Nat.Prime 1880509 := by
  apply lucas_primality _ (2 : ZMod 1880509)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (3^1 * (7^1 * (61^1 * (367^1 * 1))))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr61 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr367 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr5 : Nat.Prime 5 := by decide +kernel

private theorem pr173 : Nat.Prime 173 := by decide +kernel

private theorem pr42978391 : Nat.Prime 42978391 := by
  apply lucas_primality _ (3 : ZMod 42978391)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^1 * (3^1 * (5^1 * (7^2 * (13^2 * (173^1 * 1)))))) := hdiv
    rcases factor_step (e := 1) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr5 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 2) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 2) hq pr13 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr173 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr23 : Nat.Prime 23 := by decide +kernel

private theorem pr281 : Nat.Prime 281 := by decide +kernel

private theorem pr15737 : Nat.Prime 15737 := by
  apply lucas_primality _ (3 : ZMod 15737)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^3 * (7^1 * (281^1 * 1))) := hdiv
    rcases factor_step (e := 3) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr281 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr125897 : Nat.Prime 125897 := by
  apply lucas_primality _ (3 : ZMod 125897)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^3 * (15737^1 * 1)) := hdiv
    rcases factor_step (e := 3) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr15737 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr463300961 : Nat.Prime 463300961 := by
  apply lucas_primality _ (3 : ZMod 463300961)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^5 * (5^1 * (23^1 * (125897^1 * 1)))) := hdiv
    rcases factor_step (e := 5) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr5 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr23 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr125897 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr3106261056995265157 : Nat.Prime 3106261056995265157 := by
  apply lucas_primality _ (2 : ZMod 3106261056995265157)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (3^1 * (13^1 * (42978391^1 * (463300961^1 * 1))))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr13 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr42978391 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr463300961 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr41 : Nat.Prime 41 := by decide +kernel

private theorem pr929 : Nat.Prime 929 := by decide +kernel

private theorem pr1828273 : Nat.Prime 1828273 := by
  apply lucas_primality _ (7 : ZMod 1828273)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^4 * (3^1 * (41^1 * (929^1 * 1)))) := hdiv
    rcases factor_step (e := 4) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr41 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr929 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr503 : Nat.Prime 503 := by decide +kernel

private theorem pr7043 : Nat.Prime 7043 := by
  apply lucas_primality _ (2 : ZMod 7043)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^1 * (7^1 * (503^1 * 1))) := hdiv
    rcases factor_step (e := 1) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr503 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr1408601 : Nat.Prime 1408601 := by
  apply lucas_primality _ (3 : ZMod 1408601)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^3 * (5^2 * (7043^1 * 1))) := hdiv
    rcases factor_step (e := 3) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 2) hq pr5 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr7043 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr197204141 : Nat.Prime 197204141 := by
  apply lucas_primality _ (2 : ZMod 197204141)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (5^1 * (7^1 * (1408601^1 * 1)))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr5 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr1408601 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr29 : Nat.Prime 29 := by decide +kernel

private theorem pr131 : Nat.Prime 131 := by decide +kernel

private theorem pr337 : Nat.Prime 337 := by decide +kernel

private theorem pr5393 : Nat.Prime 5393 := by
  apply lucas_primality _ (3 : ZMod 5393)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^4 * (337^1 * 1)) := hdiv
    rcases factor_step (e := 4) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr337 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr43 : Nat.Prime 43 := by decide +kernel

private theorem pr5849 : Nat.Prime 5849 := by
  apply lucas_primality _ (3 : ZMod 5849)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^3 * (17^1 * (43^1 * 1))) := hdiv
    rcases factor_step (e := 3) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr17 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr43 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr6231386353037 : Nat.Prime 6231386353037 := by
  apply lucas_primality _ (2 : ZMod 6231386353037)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (13^1 * (29^1 * (131^1 * (5393^1 * (5849^1 * 1)))))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr13 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr29 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr131 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr5393 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr5849 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr523436453655109 : Nat.Prime 523436453655109 := by
  apply lucas_primality _ (13 : ZMod 523436453655109)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (3^1 * (7^1 * (6231386353037^1 * 1)))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr7 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr6231386353037 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr2093745814620437 : Nat.Prime 2093745814620437 := by
  apply lucas_primality _ (2 : ZMod 2093745814620437)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (523436453655109^1 * 1)) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr523436453655109 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr9058624929660165853065585137293 : Nat.Prime 9058624929660165853065585137293 := by
  apply lucas_primality _ (2 : ZMod 9058624929660165853065585137293)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (3^1 * (1828273^1 * (197204141^1 * (2093745814620437^1 * 1))))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr1828273 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr197204141 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr2093745814620437 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr71 : Nat.Prime 71 := by decide +kernel

private theorem pr17998501 : Nat.Prime 17998501 := by
  apply lucas_primality _ (7 : ZMod 17998501)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^2 * (3^1 * (5^3 * (13^2 * (71^1 * 1))))) := hdiv
    rcases factor_step (e := 2) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 3) hq pr5 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 2) hq pr13 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr71 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private theorem pr86767427989600442199996840782893522327975419317407771886893953712129 : Nat.Prime 86767427989600442199996840782893522327975419317407771886893953712129 := by
  apply lucas_primality _ (11 : ZMod 86767427989600442199996840782893522327975419317407771886893953712129)
  · rw [pow_binary]
    decide +kernel
  · intro q hq hdiv
    have h : q ∣ (2^200 * (3^1 * (17998501^1 * 1))) := hdiv
    rcases factor_step (e := 200) hq pr2 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr3 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    rcases factor_step (e := 1) hq pr17998501 h with rfl | h
    · rw [pow_binary]
      decide +kernel
    exact (hq.not_dvd_one h).elim

private def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

private theorem sigma_step {a p : ℕ} (h : a.Coprime p) (hp : p.Prime) :
    sigma (a*p) = sigma a * (1+p) := by
  rw [sigma, h.sum_divisors_mul, hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one)]
  rfl

private theorem sigma0 : sigma 4 = 7 := by decide +kernel
private theorem sigma1 : sigma 52 = 98 := by
  change sigma (4 * 13) = _
  rw [sigma_step (by decide +kernel) pr13, sigma0]

private theorem sigma2 : sigma 884 = 1764 := by
  change sigma (52 * 17) = _
  rw [sigma_step (by decide +kernel) pr17, sigma1]

private theorem sigma3 : sigma 529516 = 1058400 := by
  change sigma (884 * 599) = _
  rw [sigma_step (by decide +kernel) pr599, sigma2]

private theorem sigma4 : sigma 899647684 = 1799280000 := by
  change sigma (529516 * 1699) = _
  rw [sigma_step (by decide +kernel) pr1699, sigma3]

private theorem sigma5 : sigma 112323712290452 = 224647305120000 := by
  change sigma (899647684 * 124853) = _
  rw [sigma_step (by decide +kernel) pr124853, sigma4]

private theorem sigma6 : sigma 211225751875605600068 = 422451503751211200000 := by
  change sigma (112323712290452 * 1880509) = _
  rw [sigma_step (by decide +kernel) pr1880509, sigma5]

private theorem sigma7 : sigma 656122327285738263009657003829757230676 = 1312244654571476526019314007659369600000 := by
  change sigma (211225751875605600068 * 3106261056995265157) = _
  rw [sigma_step (by decide +kernel) pr3106261056995265157, sigma6]

private theorem sigma8 : sigma 5943566070857235091376403950682233709010664768957152961400744931200068 = 11887132141714470182752807901364467418021329537914305922801489862400000 := by
  change sigma (656122327285738263009657003829757230676 * 9058624929660165853065585137293) = _
  rw [sigma_step (by decide +kernel) pr9058624929660165853065585137293, sigma7]

private theorem sigma9 : sigma 515707941054537585178058061793174537324064732445961608256955368339414937701821255237414885551117589928520730295305409354520429499377224772 = 1031415882109075170356116123586349074648129464891923216513910736678829962165577639284873324339790070805422877263121565557987042910912000000 := by
  change sigma (5943566070857235091376403950682233709010664768957152961400744931200068 * 86767427989600442199996840782893522327975419317407771886893953712129) = _
  rw [sigma_step (by decide +kernel) pr86767427989600442199996840782893522327975419317407771886893953712129, sigma8]

private def large : Finset ℕ := {87405383394959339579064763980621083956039187778781661197069778400001,
    114299347516485290218776999051581417480974322479945249257706633292309,
    174810766789918679158129527961242167912078375557563322394139556800002,
    228598695032970580437553998103162834961948644959890498515413266584618,
    349621533579837358316259055922484335824156751115126644788279113600004,
    457197390065941160875107996206325669923897289919780997030826533169236,
    1485891517714308772844100987670558427252666192239288240350186232800017,
    2971783035428617545688201975341116854505332384478576480700372465600034,
    5943566070857235091376403950682233709010664768957152961400744931200068}

private theorem core_large_subset : large ⊆ Nat.divisors 5943566070857235091376403950682233709010664768957152961400744931200068 := by
  intro x hx
  simp only [large, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (apply Nat.mem_divisors.mpr; decide +kernel)

private theorem core_large_lower : ∀ x ∈ large, 87405383394959339579064763980621083956039187778781661197069778400001 ≤ x := by
  intro x hx
  simp only [large, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem core_large_sum : ∑ x ∈ large, x = 11813173740380273818493599254919326500827757917486106055634738511446289 := by
  decide +kernel

/-- Every prime in the stated inclusive interval gives a primitive weird number. -/
theorem primitiveWeird_of_mem_interval {r : ℕ} (hr : r.Prime)
    (hL : 86767387895726059728122685411419470204535252101564276808769998995621 ≤ r)
    (hH : r ≤ 86861571620443189841864700403818577211968808216809603350255430231222) :
    Erdos470.PrimitiveWeird (5943566070857235091376403950682233709010664768957152961400744931200068 * r) := by
  let e := 11887132141714470182752807901364467418021329537914305922801489862400000 - 136*r
  have hepos : 0 < e := by dsimp [e]; omega
  have her : e < r := by dsimp [e]; omega
  have heg : e < 87405383394959339579064763980621083956039187778781661197069778400001 := by dsimp [e]; omega
  have hcop : Nat.Coprime 5943566070857235091376403950682233709010664768957152961400744931200068 r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    change ¬r ∣ 4 * 13 * 17 * 599 * 1699 * 124853 * 1880509 * 3106261056995265157 * 9058624929660165853065585137293
    simp only [hr.dvd_mul, not_or]
    repeat' constructor
    all_goals apply Nat.not_dvd_of_pos_of_lt (by decide +kernel) (by omega)
  apply primitive_of_gap (big := large) (e := e) (by decide +kernel) hr
  · rw [Nat.abundant_iff_sum_divisors]
    change ¬ 2*5943566070857235091376403950682233709010664768957152961400744931200068 < sigma 5943566070857235091376403950682233709010664768957152961400744931200068
    rw [sigma8]
    decide +kernel
  · exact hepos
  · exact her
  · change sigma (5943566070857235091376403950682233709010664768957152961400744931200068 * r) = _
    rw [sigma_step hcop hr, sigma8]
    dsimp [e]
    omega
  · exact core_large_subset
  · exact fun x hx => heg.trans_le (core_large_lower x hx)
  · change sigma 5943566070857235091376403950682233709010664768957152961400744931200068 < _
    rw [sigma8, core_large_sum]
    dsimp [e]
    omega

/-- An explicit 138-digit member of the fixed-core family. -/
theorem primitiveWeird_138 :
    Erdos470.PrimitiveWeird 515707941054537585178058061793174537324064732445961608256955368339414937701821255237414885551117589928520730295305409354520429499377224772 :=
  primitiveWeird_of_mem_interval pr86767427989600442199996840782893522327975419317407771886893953712129 (by decide +kernel) (by decide +kernel)

#print axioms Erdos470.Gap.primitive_of_gap
#print axioms primitiveWeird_of_mem_interval
#print axioms primitiveWeird_138

end Erdos470.Gap.Explicit
