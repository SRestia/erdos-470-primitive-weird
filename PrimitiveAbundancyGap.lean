import FormalConjectures.ErdosProblems.«470»
import Mathlib.Tactic

/-! Quantitative primitive-divisor extraction for Erdős 470(ii). -/

namespace Erdos470

theorem exists_primitiveWeird_divisor {n : ℕ} (hn : n.Weird) :
    ∃ d : ℕ, d ∣ n ∧ PrimitiveWeird d := by
  let P : ℕ → Prop := fun d => d ∣ n ∧ d.Weird
  classical
  have he : ∃ d, P d := ⟨n, dvd_refl _, hn⟩
  let d := Nat.find he
  have hd : P d := Nat.find_spec he
  refine ⟨d, hd.1, hd.2, ?_⟩
  intro k hk hkw
  obtain ⟨hkd, hlt⟩ := Nat.mem_properDivisors.mp hk
  exact Nat.find_min he hlt ⟨hkd.trans hd.1, hkw⟩

/-- Each weird n has a primitive weird divisor at least 1/(h(n)-2).
This includes n already primitive. The index uses the official rational definition. -/
theorem primitiveWeird_size_certificate {n : ℕ} (hn : n.Weird) :
    ∃ d : ℕ, d ∣ n ∧ PrimitiveWeird d ∧ 1 ≤ (d : ℚ) * (AbundancyIndex n - 2) := by
  obtain ⟨d, hd, hp⟩ := exists_primitiveWeird_divisor hn
  refine ⟨d, hd, hp, ?_⟩
  have hpos : 0 < (d : ℚ) := by exact_mod_cast hp.1.pos
  have hs : 2*d + 1 ≤ ∑ i ∈ d.divisors, i := by
    have hh := Nat.abundant_iff_sum_divisors.mp hp.1.1
    omega
  have hc : (2 : ℚ)*d + 1 ≤ ((∑ i ∈ d.divisors, i : ℕ) : ℚ) := by exact_mod_cast hs
  have hmono := Nat.abundancyIndex_le_of_dvd hn.pos.ne' hd
  change ((∑ i ∈ d.divisors, i : ℕ) : ℚ) / d ≤ AbundancyIndex n at hmono
  have hx := (div_le_iff₀ hpos).mp hmono
  linarith only [hc, hx]

/-- A quantitative sufficient criterion on ordinary weird numbers for the exact
platform target. For N = 0 we use 1/(N+1) as at every other cutoff. -/
theorem infinite_primitiveWeird_of_small_excess
    (h : ∀ N : ℕ, ∃ n : ℕ, n.Weird ∧ AbundancyIndex n < 2 + 1 / ((N : ℚ)+1)) :
    Set.Infinite PrimitiveWeird := by
  change {n : ℕ | PrimitiveWeird n}.Infinite
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hn, hi⟩ := h N
  obtain ⟨d, _, hp, hd⟩ := primitiveWeird_size_certificate hn
  refine ⟨d, hp, ?_⟩
  by_contra! hle
  have hx : (d : ℚ) ≤ (N : ℚ) + 1 := by exact_mod_cast (show d ≤ N+1 by omega)
  have hdiff : 0 ≤ AbundancyIndex n - 2 := by
    have t := Nat.abundant_iff_two_lt_abundancyIndex.mp hn.1
    exact sub_nonneg.mpr t.le
  have hcontra := mul_le_mul_of_nonneg_right hx hdiff
  have hlt : AbundancyIndex n - 2 < 1 / ((N : ℚ)+1) := by linarith only [hi]
  have hbound := (lt_div_iff₀ (by positivity : 0 < (N : ℚ)+1)).mp hlt
  linarith only [hd, hcontra, hbound]

#print axioms primitiveWeird_size_certificate
#print axioms infinite_primitiveWeird_of_small_excess

end Erdos470
