import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GoldWeird
open Finset

private theorem odd_part {i j a b : ℕ} (ha : Odd a) (hb : Odd b) (he : 2^i*a=2^j*b) : a=b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using he
    | succ j =>
      obtain ⟨v,hv⟩ := ha
      simp only [pow_zero,one_mul,pow_succ] at he
      have : a=2*(2^j*b) := by nlinarith
      omega
  | succ i hi =>
    cases j with
    | zero =>
      obtain ⟨v,hv⟩ := hb
      simp only [pow_zero,one_mul,pow_succ] at he
      have : 2*(2^i*a)=b := by nlinarith
      omega
    | succ j =>
      apply hi (j:=j)
      simp only [pow_succ] at he
      nlinarith

private theorem block (base : ℕ) (hb : 0<base) (k v : ℕ) (hv : v<2^k) :
    ∃ s : Finset ℕ, (∀ z∈s, ∃ i<k, z=2^i*base) ∧ ∑ z∈s,z=v*base := by
  induction k generalizing v with
  | zero =>
    have : v=0 := by simpa using hv
    exact ⟨∅,by simp,by simp [this]⟩
  | succ k ih =>
    by_cases low : v<2^k
    · obtain ⟨s,hs,ht⟩ := ih v low
      exact ⟨s,fun z hz => by obtain ⟨i,hi,he⟩ := hs z hz; exact ⟨i,by omega,he⟩,ht⟩
    · have rem : v-2^k<2^k := by rw [pow_succ] at hv; omega
      obtain ⟨s,hs,ht⟩ := ih _ rem
      have fresh : 2^k*base ∉ s := by
        intro h
        obtain ⟨i,hi,he⟩ := hs _ h
        have hpow : (2:ℕ)^i < 2^k := pow_lt_pow_right₀ (by decide) hi
        exact (Nat.mul_lt_mul_of_pos_right hpow hb).ne he.symm
      refine ⟨insert (2^k*base) s,?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨k,by omega,rfl⟩
        · obtain ⟨i,hi,he⟩ := hs z hz; exact ⟨i,by omega,he⟩
      · rw [sum_insert fresh,ht,← Nat.add_mul]
        congr 1; omega

private def Support (s : Finset ℕ) (base k : ℕ) : Prop := ∀ z∈s, ∃ i<k,z=2^i*base

private theorem separated {s t : Finset ℕ} {a b k l : ℕ} (hs : Support s a k) (ht : Support t b l)
    (ha : Odd a) (hb : Odd b) (hne : a≠b) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,_,he⟩ := hs z hz
  obtain ⟨j,_,he'⟩ := ht z hz'
  exact hne (odd_part ha hb (he.symm.trans he'))

private theorem support_proper {s : Finset ℕ} {a h t k : ℕ} (hs : Support s a h)
    (hd : a∣t) (hle : h≤k+1) (hsize : ∀ i<h, 2^i*a<2^k*t) :
    s⊆(2^k*t).properDivisors := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := hs z hz
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) hd,hsize i hi⟩

theorem pseudoperfect_of_rep {k p q r v w : ℕ}
    (hp : 1<p) (hpq : p<q) (hop : Odd p) (hoq : Odd q)
    (hr : r<2^(k+1)) (hv : v<2^(k+1)) (hw : w<2^(k+1))
    (hrep : p*q=r+v*p+w*q) : (2^k*(p*q)).Pseudoperfect := by
  have hpow : 0<(2:ℕ)^k := by positivity
  have hp0 : 0<p := by omega
  have hq0 : 0<q := by omega
  have hprod : q<p*q := by nlinarith [Nat.mul_le_mul_right q (show 2≤p by omega)]
  have ho1 : Odd 1 := by decide
  have hopq := hop.mul hoq
  obtain ⟨a,ha,ha'⟩ := block 1 (by decide) (k+1) r hr
  obtain ⟨b,hb,hb'⟩ := block p hp0 (k+1) v hv
  obtain ⟨c,hc,hc'⟩ := block q hq0 (k+1) w hw
  obtain ⟨f,hf,hf'⟩ := block (p*q) (by positivity) k (2^k-1) (by omega)
  have disab := separated ha hb ho1 hop (by omega)
  have disac := separated ha hc ho1 hoq (by omega)
  have disaf := separated ha hf ho1 hopq (by omega)
  have disbc := separated hb hc hop hoq (by omega)
  have disbf := separated hb hf hop hopq (by omega)
  have discf := separated hc hf hoq hopq (by omega)
  have ordinary (a : ℕ) (ha : a<p*q) (i : ℕ) (hi : i<k+1) :
      2^i*a<2^k*(p*q) := by
    calc
      2^i*a ≤ 2^k*a := Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) (by omega))
      _ < _ := Nat.mul_lt_mul_of_pos_left ha hpow
  refine ⟨by positivity,a∪b∪c∪f,?_,?_⟩
  · apply Finset.union_subset
    · apply Finset.union_subset
      · apply Finset.union_subset
        · exact support_proper ha (one_dvd _) (by omega) (ordinary _ (by omega))
        · exact support_proper hb (dvd_mul_right p q) (by omega) (ordinary _ (by omega))
      · exact support_proper hc (dvd_mul_left q p) (by omega) (ordinary _ (by omega))
    · exact support_proper hf (dvd_refl _) (by omega) (fun i hi =>
        Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by decide) hi) (by positivity))
  · rw [sum_union (by simp [disaf,disbf,discf]),sum_union (by simp [disac,disbc]),sum_union disab,
      ha',hb',hc',hf',mul_one,←hrep]
    have hz : 2^k-1+1=2^k := by omega
    nlinarith [congrArg (fun t => t*(p*q)) hz]
end GoldWeird
