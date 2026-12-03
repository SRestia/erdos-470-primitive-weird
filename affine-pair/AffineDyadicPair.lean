import OfficialPrimitiveCriterion
import WeirdBridge

/-! A sufficient condition for Erdős problem 470(ii), using the accepted R3.H1 criterion. -/

namespace Erdos470.AffineDyadicPair

/-- For this prime pattern the divisor sum exceeds twice the integer by precisely `8*d`. -/
private theorem excess {d p q : ℕ} (hd : 16 ≤ d)
    (hp : p + 1 = 3 * d) (hq : q + 11 = 6 * d) :
    (2 * d - 1) * (p + 1) * (q + 1) = 2 * d * p * q + 8 * d := by
  have hsub : 1 ≤ 2 * d := by omega
  zify [hsub] at hp hq ⊢
  rw [show (p : ℤ) = 3 * d - 1 by omega, show (q : ℤ) = 6 * d - 11 by omega]
  ring

/-- No block starting at `b*p+c*q` of width `2*d` contains the excess. -/
private theorem avoids_blocks {d p q : ℕ} (hd : 16 ≤ d)
    (hp : p + 1 = 3 * d) (hq : q + 11 = 6 * d) (b c : ℕ) :
    ¬ (b * p + c * q ≤ 8 * d ∧ 8 * d < b * p + c * q + 2 * d) := by
  rintro ⟨hlo, hhi⟩
  have hc : c ≤ 1 := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show 2 ≤ c by omega)
    omega
  have hb : b ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show 3 ≤ b by omega)
    omega
  interval_cases c <;> interval_cases b <;> simp only [Nat.zero_mul, Nat.one_mul] at * <;> omega

/-- A simultaneous prime pair supplies an explicit primitive weird number. -/
theorem primitive_of_pair (k : ℕ) (hk : 4 ≤ k)
    (hp : (3 * 2 ^ k - 1).Prime) (hq : (6 * 2 ^ k - 11).Prime) :
    Erdos470.PrimitiveWeird (2 ^ k * (3 * 2 ^ k - 1) * (6 * 2 ^ k - 11)) := by
  let d : ℕ := 2 ^ k
  let p := 3 * d - 1
  let q := 6 * d - 11
  have hd : 16 ≤ d := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk
  have heqP : p + 1 = 3 * d := by dsimp [p]; omega
  have heqQ : q + 11 = 6 * d := by dsimp [q]; omega
  have hM : 2 ^ (k + 1) = 2 * d := by simp [d, pow_succ, Nat.mul_comm]
  change Erdos470.PrimitiveWeird (2 ^ k * p * q)
  apply OMA.solution k p q hp hq
  · omega
  · omega
  · omega
  · rw [hM, excess hd heqP heqQ]
    omega
  · intro b c _ _
    rw [hM, excess hd heqP heqQ, Nat.add_sub_cancel_left]
    exact avoids_blocks hd heqP heqQ b c

/-- A composite odd factor in the size range produces an explicit pseudoperfect representation. -/
private theorem pseudoperfect_of_composite {k t u : ℕ} (hd : 16 ≤ 2 ^ k)
    (ht : 1 < t) (hsize : t ≤ 6 * 2 ^ k) (hu : 2 * 2 ^ k < u)
    (htodd : Odd t) (huodd : Odd u) (hcomp : ¬t.Prime) :
    (2 ^ k * t * u).Pseudoperfect := by
  let a := t.minFac
  have ha : 1 < a := (Nat.minFac_prime (by omega : t ≠ 1)).one_lt
  have hsq : a ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) hcomp
  have hsmall : a < 2 * 2 ^ k := by
    by_contra! h
    have hprod := Nat.mul_le_mul (show 4 ≤ a by omega) h
    nlinarith only [hprod, hsize, hsq, hd]
  obtain ⟨s, hs⟩ := Nat.minFac_dvd t
  change t = a * s at hs
  have hspos : 0 < s := by
    by_contra! h
    simp [show s = 0 by omega] at hs
    omega
  have has : Odd a := htodd.of_dvd_nat (Nat.minFac_dvd t)
  have hss : Odd s := htodd.of_dvd_nat ⟨a, by simpa [Nat.mul_comm] using hs⟩
  have hau : a < s * u := lt_of_lt_of_le (by omega : a < u) (Nat.le_mul_of_pos_left _ hspos)
  have hM : 2 ^ (k+1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hh := GoldWeird.pseudoperfect_of_rep (k := k) (r := 0) (v := 0) (w := a)
    ha hau has (hss.mul huodd) (by positivity) (by positivity) (hM ▸ hsmall) (by simp)
  have hprod : 2 ^ k * t * u = 2 ^ k * (a * (s * u)) := by
    calc 2 ^ k * t * u = 2 ^ k * (a * s) * u := congrArg (fun z => 2 ^ k * z * u) hs
         _ = _ := by ring
  rwa [hprod]

/-- Exact characterization for the two affine factors; a composite factor gives pseudoperfection. -/
theorem primitive_iff_pair (k : ℕ) (hk : 4 ≤ k) :
    Erdos470.PrimitiveWeird (2 ^ k * (3 * 2 ^ k - 1) * (6 * 2 ^ k - 11)) ↔
      (3 * 2 ^ k - 1).Prime ∧ (6 * 2 ^ k - 11).Prime := by
  refine ⟨?_, fun ⟨hp,hq⟩ => primitive_of_pair k hk hp hq⟩
  intro hw
  let d : ℕ := 2 ^ k
  let p := 3 * d - 1
  let q := 6 * d - 11
  have hd : 16 ≤ d := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk
  have heqP : p + 1 = 3 * d := by dsimp [p]; omega
  have heqQ : q + 11 = 6 * d := by dsimp [q]; omega
  obtain ⟨v, hv⟩ : 2 ∣ d := dvd_pow_self _ (by omega : k ≠ 0)
  have hpo : Odd p := ⟨3 * v - 1, by omega⟩
  have hqo : Odd q := ⟨6 * v - 6, by omega⟩
  change p.Prime ∧ q.Prime
  have hn : ¬(d * p * q).Pseudoperfect := hw.1.2
  constructor
  · by_contra h
    exact hn (pseudoperfect_of_composite hd (by omega) (by omega) (by omega) hpo hqo h)
  · by_contra h
    have hh := pseudoperfect_of_composite hd (by omega) (by omega) (by omega) hqo hpo h
    exact hn (by simpa only [Nat.mul_right_comm] using hh)

/-- Unboundedly many prime-pair exponents suffice for the original infinite-set statement. -/
theorem infinite_of_unbounded_pairs
    (h : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (3 * 2 ^ k - 1).Prime ∧ (6 * 2 ^ k - 11).Prime) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  change {n : ℕ | Erdos470.PrimitiveWeird n}.Infinite
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k, hk, hp, hq⟩ := h (max N 4)
  obtain ⟨hNk, h4⟩ := max_le_iff.mp hk
  refine ⟨_, primitive_of_pair k h4 hp hq, ?_⟩
  have h1 := Nat.le_mul_of_pos_right (2 ^ k) hp.pos
  have h2 := Nat.le_mul_of_pos_right (2 ^ k * (3 * 2 ^ k - 1)) hq.pos
  exact lt_of_le_of_lt hNk (lt_of_lt_of_le Nat.lt_two_pow_self (h1.trans h2))

#print axioms primitive_of_pair
#print axioms primitive_iff_pair
#print axioms infinite_of_unbounded_pairs

end Erdos470.AffineDyadicPair
