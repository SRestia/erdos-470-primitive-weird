import SignedRunGrowth
import WeirdBridge
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace GoldWeird.QuotientBound
open Finset

/- The divisor identities and the bridge to BadRun follow CubicWeird.lean. -/
private theorem sigma_formula {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hpq : p<q) :
    (∑ i ∈ (2^k*(p*q)).divisors,i)=(2^(k+1)-1)*(p+1)*(q+1) := by
  have hcp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hcq : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hcpq := (Nat.coprime_primes hp hq).mpr (by omega)
  rw [((hcp.mul_right hcq).pow_left k).sum_divisors_mul,hcpq.sum_divisors_mul,
    Nat.sum_divisors_prime_pow Nat.prime_two]
  have geom := geom_sum_mul_add (1:ℕ) (k+1)
  simp only [one_add_one_eq_two,mul_one] at geom
  rw [show ∑ i∈range (k+1), 2^i = 2^(k+1)-1 by omega]
  simp [Nat.Prime.divisors,hp,hq,Ne.symm hp.ne_one,Ne.symm hq.ne_one,mul_assoc,add_comm]

private theorem derive_run (m p q A : ℤ) (hm : 0≤m) (hmp : m<p) (hpq : p<q)
    (hA : A=m*(p+1)-(p-m)*q) (hpos : 0<A)
    (noRep : ∀ r v w : ℤ, 0≤r → r≤m → 0≤v → v≤m → 0≤w → w≤m →
      p*q ≠ r+v*p+w*q) :
    BadRun p q (p-m) (A/q).toNat := by
  intro i hi
  have hq0 : 0<q := by omega
  have hp0 : 0<p := by omega
  let x := p-m+(i:ℤ)
  have hx0 : 0≤x := by dsimp [x]; omega
  have hdiv : 0≤A/q := Int.ediv_nonneg hpos.le hq0.le
  have hiq : (i:ℤ)*q≤A := (Int.le_ediv_iff_mul_le hq0).mp (by omega)
  have hxm : x*q≤m*(p+1) := by dsimp [x]; nlinarith
  have hxp : x≤m := by
    by_contra! hh
    have h1 := mul_nonneg (show 0≤x-m-1 by omega) hq0.le
    have h2 := mul_nonneg (show 0≤m by omega) (show 0≤q-p-1 by omega)
    nlinarith
  have hnonnegative := mul_nonneg hx0 hq0.le
  let r := (x*q)%p
  let v := (x*q)/p
  have hr : 0≤r := Int.emod_nonneg _ (by omega)
  have hrp : r<p := Int.emod_lt_of_pos _ hp0
  have hv : 0≤v := Int.ediv_nonneg hnonnegative hp0.le
  have hvr : r+v*p=x*q := Int.emod_add_ediv_mul _ _
  have hvm : v≤m := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0≤v-m-1 by omega) hp0.le]
  have hrbig : m<r := by
    by_contra! h
    apply noRep r v (p-x) hr h hv hvm (by omega) (by dsimp [x]; omega)
    nlinarith
  have hrpos : 0<r := by omega
  have hneg : (-(p-m+(i:ℤ))*q)%p=p-r := by
    have h : -(p-m+(i:ℤ))*q=(p-r)+(-v-1)*p := by dsimp [x] at hvr; nlinarith
    rw [h,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hneg]; omega

/-- The quotient bound for the native Mathlib definition of a weird number. -/
theorem weird_quotient_product (k p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hpq : p<q)
    (hw : (2^k*(p*q)).Weird) :
    let m : ℤ := 2^(k+1)-1
    let n : ℕ := 2^k*(p*q)
    let A : ℤ := (∑ i∈n.divisors,i : ℕ) - 2*(n:ℤ)
    (A/q)*(A/q+1) ≤ (p:ℤ)-m-2 := by
  dsimp only
  let m : ℤ := 2^(k+1)-1
  let n : ℕ := 2^k*(p*q)
  let A : ℤ := (∑ i∈n.divisors,i : ℕ) - 2*(n:ℤ)
  change (A/q)*(A/q+1) ≤ (p:ℤ)-m-2
  have h2 : (0:ℕ)<2^(k+1) := by positivity
  have hm : (0:ℤ)≤m := by
    dsimp [m]
    have hh : (0:ℤ)<2^(k+1) := by positivity
    omega
  have hnA : 0<A := by
    have h := Nat.abundant_iff_sum_divisors.mp hw.1
    change 2*n < ∑ i∈n.divisors,i at h
    dsimp [A]; omega
  have ha : A=m*((p:ℤ)+1)-((p:ℤ)-m)*q := by
    dsimp [A,n,m]
    rw [sigma_formula hp hq hp2 hpq]
    push_cast [Nat.cast_sub (show 1≤2^(k+1) by omega)]
    rw [pow_succ]
    ring
  have ho := hp.odd_of_ne_two (by omega)
  have ho' := hq.odd_of_ne_two (by omega)
  have noRep (r v w : ℤ) (hr : 0≤r) (hrm : r≤m) (hv : 0≤v) (hvm : v≤m)
      (hw0 : 0≤w) (hwm : w≤m) : (p:ℤ)*q ≠ r+v*p+w*q := by
    intro h
    apply hw.2
    apply pseudoperfect_of_rep hp.one_lt hpq ho ho' (r:=r.toNat) (v:=v.toNat) (w:=w.toNat)
    · dsimp [m] at hrm; have hh : ((2^(k+1):ℕ):ℤ)=2^(k+1) := by norm_cast
      omega
    · dsimp [m] at hvm; have hh : ((2^(k+1):ℕ):ℤ)=2^(k+1) := by norm_cast
      omega
    · dsimp [m] at hwm; have hh : ((2^(k+1):ℕ):ℤ)=2^(k+1) := by norm_cast
      omega
    · zify
      simpa [Int.toNat_of_nonneg hr,Int.toNat_of_nonneg hv,Int.toNat_of_nonneg hw0] using h
  have hmp : m<p := by
    by_contra! h
    exact noRep 0 0 p (by omega) hm (by omega) hm (by omega) h (by ring)
  have lower : m<A := by
    by_contra! h
    exact noRep (m-A) m m (by omega) (by omega) hm le_rfl hm le_rfl (by nlinarith)
  have dlt : (p:ℤ)-m<m := by
    by_contra! h
    nlinarith [mul_nonneg (show 0≤(p:ℤ)-2*m by omega) (show 0≤(q:ℤ)-m by omega),
      mul_nonneg hm (show 0≤(q:ℤ)-2*m by omega)]
  have notdvd : ¬(p:ℤ)∣(q:ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr (by omega)))
  by_cases hlarge : (q:ℤ) ≤ A
  · exact quotient_product_of_bad_run m p ((p:ℤ)-m) q A (by omega) dlt (by omega)
      (by omega) notdvd ha hlarge (derive_run _ _ _ _ hm hmp (by omega) ha hnA noRep)
  · have hz : A/q=0 := Int.ediv_eq_zero_of_lt hnA.le (by omega)
    have hmod : (p:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp ho
    have hmm : m % 2 = 1 := by dsimp [m]; rw [pow_succ]; omega
    rw [hz]; omega

#print axioms weird_quotient_product
end GoldWeird.QuotientBound
