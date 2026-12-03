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

private theorem pseudoperfect_multiple {d m : ℕ} (hd : d.Pseudoperfect) (hm : 0 < m) :
    (d*m).Pseudoperfect := by
  obtain ⟨hd,s,hs,hv⟩ := hd
  refine ⟨Nat.mul_pos hd hm, s.image (· * m), ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := Nat.mem_properDivisors.mp (hs hi)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right h₁ m, Nat.mul_lt_mul_of_pos_right h₂ hm⟩
  · rw [Finset.sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_right hm h)]
    simpa [Finset.sum_mul] using congrArg (· * m) hv

private theorem small_divisor_sum {d n : ℕ} (hp : PrimitiveWeird n) (hd : d ∣ n) (hlt : d < n) :
    ∑ i ∈ d.divisors, i ≤ 2*d := by
  by_contra! h
  have ha := Nat.abundant_iff_sum_divisors.mpr h
  have hw := hp.2 d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  by_cases hs : d.Pseudoperfect
  · obtain ⟨m,rfl⟩ := hd
    apply hp.1.2 (pseudoperfect_multiple hs _)
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at hlt
  · exact hw ⟨ha, hs⟩

private theorem sigma_pow_step (p e : ℕ) (hp : p.Prime) :
    ∑ i ∈ (p^(e+1)).divisors, i = 1 + p * ∑ i ∈ (p^e).divisors, i := by
  rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

private theorem pow_cutoff {n p m e N : ℕ} (hpw : PrimitiveWeird n) (hp : p.Prime)
    (hc : p.Coprime m) (he : n = p^(e+1)*m)
    (hgap : 2 + 1 / ((N : ℚ)+1) ≤ AbundancyIndex n) :
    p^(e+1) ≤ 2*(N+1) := by
  have hn := hpw.1.pos
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [he,hz] at hn
  have hpre : (p^e*m)*p = n := by rw [he,pow_succ]; ring
  have hpos := Nat.mul_pos (pow_pos hp.pos e) hm
  have hlt : p^e*m < n := by rw [←hpre]; exact lt_mul_of_one_lt_right hpos hp.one_lt
  have hsmall := small_divisor_sum hpw (Dvd.intro p hpre) hlt
  have hsmall' := small_divisor_sum hpw (show m ∣ n by rw [he]; exact dvd_mul_left _ _) (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos hp.pos e)) hlt)
  have hs : (∑ i ∈ n.divisors, i) ≤ 2*n+2*m := by
    rw [he, (hc.pow_left (e+1)).sum_divisors_mul, sigma_pow_step _ _ hp]
    rw [(hc.pow_left e).sum_divisors_mul] at hsmall
    have hmul := Nat.mul_le_mul_left p hsmall
    rw [pow_succ]
    nlinarith only [hmul,hsmall']
  change 2 + 1 / ((N : ℚ) + 1) ≤ ((∑ i ∈ n.divisors, i : ℕ) : ℚ) / n at hgap
  have hl := (le_div_iff₀ (show 0 < (n : ℚ) by exact_mod_cast hn)).mp hgap
  have hu : ((∑ i ∈ n.divisors, i : ℕ) : ℚ) ≤ 2*n+2*m := by exact_mod_cast hs
  have hfrac : (n : ℚ) / ((N : ℚ)+1) ≤ 2*m := by
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl,hu]
  have hb := (div_le_iff₀ (show (0 : ℚ) < (N : ℚ)+1 by positivity)).mp hfrac
  have hb' : n ≤ 2*m*(N+1) := by exact_mod_cast hb
  apply Nat.le_of_mul_le_mul_right (c := m)
  · rw [←he]
    nlinarith only [hb']
  · exact hm

/-- Above index 2 + 1/(N+1), every primitive weird number divides the
factorial of 2(N+1). This makes the cutoff on *all* such integers explicit. -/
theorem primitiveWeird_dvd_factorial {n N : ℕ} (hpw : PrimitiveWeird n)
    (hgap : 2 + 1 / ((N : ℚ)+1) ≤ AbundancyIndex n) :
    n ∣ (2*(N+1)).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  have he := (Nat.Prime.pow_dvd_iff_le_factorization hp hpw.1.pos.ne').mp hk
  cases hval : n.factorization p with
  | zero =>
    have : k = 0 := by omega
    simp [this]
  | succ e =>
    let m := n / (p^n.factorization p)
    have hdecomp := Nat.ordProj_mul_ordCompl_eq_self n p
    have hc := Nat.coprime_ordCompl hp hpw.1.pos.ne'
    change p ^ n.factorization p * m = n at hdecomp
    have h := pow_cutoff hpw hp (m := m) hc (by simpa [hval] using hdecomp.symm) hgap
    apply Nat.dvd_factorial (pow_pos hp.pos k)
    exact (Nat.pow_le_pow_right hp.pos (by omega : k ≤ e+1)).trans h

theorem infinite_primitiveWeird_iff_small_excess :
    Set.Infinite PrimitiveWeird ↔
      ∀ N : ℕ, ∃ n : ℕ, n.Weird ∧ AbundancyIndex n < 2 + 1 / ((N : ℚ)+1) := by
  refine ⟨?_, infinite_primitiveWeird_of_small_excess⟩
  intro hi N
  change {n : ℕ | PrimitiveWeird n}.Infinite at hi
  obtain ⟨n, hp, hn⟩ := Set.infinite_iff_exists_gt.mp hi ((2*(N+1)).factorial)
  refine ⟨n,hp.1,?_⟩
  by_contra! h
  exact hn.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) (primitiveWeird_dvd_factorial hp h))

#print axioms primitiveWeird_dvd_factorial
#print axioms infinite_primitiveWeird_iff_small_excess

#print axioms primitiveWeird_size_certificate
#print axioms infinite_primitiveWeird_of_small_excess

end Erdos470
