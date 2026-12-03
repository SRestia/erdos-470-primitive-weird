import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace GoldWeird

/-- A run of length T+1 of negative residues in the missing interval. -/
def BadRun (p q d : ℤ) (T : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ T → 1 ≤ (-(d + i) * q) % p ∧ (-(d + i) * q) % p < d

theorem run_linear {p q d : ℤ} {T : ℕ}
    (hsmall : 2*d < p) (hT : 1 ≤ T) (hbad : BadRun p q d T) :
    ∃ e s b : ℤ, q = s*p+e ∧
      (∀ i : ℕ, i ≤ T → (-(d+i)*q)%p = b*p-d*e-i*e) := by
  let u (i : ℕ) : ℤ := (-(d+i)*q)%p
  let e := u 0 - u 1
  have hstep (i : ℕ) : (u i - u (i+1)) ≡ q [ZMOD p] := by
    have h := (Int.mod_modEq (-(d+(i:ℤ))*q) p).sub
      (Int.mod_modEq (-(d+((i+1:ℕ):ℤ))*q) p)
    convert h using 1; push_cast; ring
  obtain ⟨s,hs⟩ := Int.modEq_iff_add_fac.mp (hstep 0)
  have he : q = s*p+e := by dsimp [e]; linarith [mul_comm s p]
  have uniqueStep (i : ℕ) (hi : i+1 ≤ T) : u i - u (i+1) = e := by
    obtain ⟨c,hc⟩ := Int.modEq_iff_add_fac.mp ((hstep 0).trans (hstep i).symm)
    have h0 : 1 ≤ u 0 ∧ u 0 < d := hbad 0 (by omega)
    have h1 : 1 ≤ u 1 ∧ u 1 < d := hbad 1 hT
    have hx : 1 ≤ u i ∧ u i < d := hbad i (by omega)
    have hy : 1 ≤ u (i+1) ∧ u (i+1) < d := hbad (i+1) hi
    dsimp [e]
    by_cases h : c = 0
    · simpa [h] using hc
    · have hp : 0 ≤ p := by omega
      by_cases hcpos : 0 < c
      · have := mul_nonneg hp (show 0 ≤ c-1 by omega)
        nlinarith
      · have := mul_nonneg hp (show 0 ≤ -c-1 by omega)
        nlinarith
  have progression (i : ℕ) (hi : i ≤ T) : u i = u 0 - i * e := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := uniqueStep i hi
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih (by omega)]
  have hbase : u 0 = (-d*q)%p := by simp [u]
  let z := (-d*q) / p
  have hz : u 0 + z*p = -d*q := by
    rw [hbase]; exact Int.emod_add_ediv_mul _ _
  refine ⟨e,s,-(z+d*s),he,?_⟩
  intro i hi
  change u i = _
  rw [progression i hi]
  rw [he] at hz
  nlinarith

end GoldWeird
