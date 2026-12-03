import FormalConjectures.ErdosProblems.«470»
import Mathlib.Tactic

/-! Certificates of primitive weirdness from a gap in the proper-divisor sums. -/

namespace Erdos470
namespace Gap

open Finset

/-- A sufficiently large terminal prime forces all proper divisors of a weird
product to be non-abundant. Only the integer excess and the old core enter. -/
theorem primitive_of_terminal {m r e : ℕ} (hm : 0 < m) (hr : r.Prime)
    (hw : (m*r).Weird) (hcore : ¬m.Abundant)
    (hs : ∑ x ∈ (m*r).divisors, x = 2*(m*r) + e) (her : e < r) :
    PrimitiveWeird (m*r) := by
  refine ⟨hw, ?_⟩
  intro d hd hwd
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨t, ht⟩ := hdvd
  have hn : m*r ≠ 0 := Nat.mul_ne_zero hm.ne' hr.ne_zero
  have ht0 : t ≠ 0 := by intro h; exact hn (by simpa only [h, Nat.mul_zero] using ht)
  have ht1 : t ≠ 1 := by intro h; simp [h] at ht; omega
  by_cases htr : t ∣ r
  · obtain h | h := (Nat.dvd_prime hr).mp htr
    · exact ht1 h
    · subst t
      have hdm : m = d := Nat.eq_of_mul_eq_mul_right hr.pos ht
      exact hcore (hdm ▸ hwd.1)
  · let B := d.divisors.image (fun j => j*t)
    have hrB : r ∉ B := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact htr (hj ▸ Nat.dvd_mul_left t j)
    have hsub : insert r B ⊆ (m*r).divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with heq | hb
      · rw [heq]
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left r m, hn⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact Nat.mem_divisors.mpr ⟨ht ▸ Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hj) t, hn⟩
    have hsum : ∑ j ∈ B, j = (∑ j ∈ d.divisors, j) * t := by
      rw [Finset.sum_mul]
      exact Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ht0) h)
    have hle : (∑ j ∈ insert r B, j) ≤ ∑ j ∈ (m*r).divisors, j :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hrB, hsum, hs, ht] at hle
    have hab := Nat.abundant_iff_sum_divisors.mp hwd.1
    have hmul := Nat.mul_le_mul_right t hab.le
    rw [Nat.mul_assoc] at hmul
    omega

/-- The displayed large divisors of the deficient core leave too little mass
to represent the positive excess of the product. -/
theorem primitive_of_gap {m r e : ℕ} (hm : 0 < m) (hr : r.Prime)
    (hcore : ¬m.Abundant) (he : 0 < e) (her : e < r)
    (hs : ∑ x ∈ (m*r).divisors, x = 2*(m*r) + e)
    (big : Finset ℕ) (hb : big ⊆ m.divisors) (hlarge : ∀ x ∈ big, e < x)
    (hbudget : (∑ x ∈ m.divisors, x) < (∑ x ∈ big, x) + e) :
    PrimitiveWeird (m*r) := by
  apply primitive_of_terminal hm hr _ hcore hs her
  refine ⟨Nat.abundant_iff_sum_divisors.mpr (by omega), ?_⟩
  rintro ⟨_, s, hsub, hsum⟩
  let T := (m*r).properDivisors \ s
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m*r)
  have hpart := Finset.sum_sdiff hsub (f := fun i : ℕ => i)
  have hT : ∑ i ∈ T, i = e := by dsimp [T]; omega
  have hcover : T ⊆ m.divisors \ big := by
    intro x hx
    have hxle : x ≤ e := hT ▸ Finset.single_le_sum (f := fun z : ℕ => z) (fun i _ => Nat.zero_le i) hx
    have hxp := Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hxp.1
    have hv1 : v = 1 := by
      rcases (Nat.dvd_prime hr).mp hv with h | h
      · exact h
      · subst v
        have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hxp.1 (Nat.mul_pos hm hr.pos)
        have hur : r ∣ x := huv ▸ Nat.dvd_mul_left r u
        have := Nat.le_of_dvd hxpos hur
        omega
    have hux : x = u := by simpa [hv1] using huv.symm
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hux ▸ hu, hm.ne'⟩,
      fun hb' => (hlarge x hb').not_ge hxle⟩
  have ha : (∑ i ∈ T, i) ≤ ∑ i ∈ m.divisors \ big, i :=
    Finset.sum_le_sum_of_subset hcover
  have hb' := Finset.sum_sdiff hb (f := fun i : ℕ => i)
  omega

end Gap
end Erdos470
