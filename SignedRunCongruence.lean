import SignedRunGrowth

namespace GoldWeird

/-- Cubic separation forces one of the two exact divisibility relations.
The input is any positive integral affine missing-residue segment. -/
theorem small_step_divisibility (m p d q A s e b T : ℤ)
    (hd : 0 < d) (hdm : d < m) (hp : p = m+d) (hshape : q=s*p+e)
    (ha : A=m*(p+1)-d*q) (hA : 0 < A) (hhi : A < (T+1)*q) (ht : 1 ≤ T)
    (hs : 1 ≤ s) (hsb : s ≤ |e|+1) (he : e ≠ 0) (hl : |e| < d)
    (hu : 1 ≤ b*p-d*e ∧ b*p-d*e < d)
    (hv : 1 ≤ b*p-(d+T)*e ∧ b*p-(d+T)*e < d)
    (hm : 64*(|e|+2)^3 ≤ m) :
    (s+1) ∣ e ∨ (s+1) ∣ e+1 := by
  let h := |e|
  let H := s+1
  let D := m-s*d
  have hpos : 0 < h := abs_pos.mpr he
  have hH : 2 ≤ H := by dsimp [H]; omega
  have hHmax : H ≤ h+2 := by dsimp [H,h]; omega
  have hp0 : 0 < p := by omega
  have hH0 : 0 < H := by omega
  have hscale : 64*(h+2)^3 ≤ m := hm
  have heb : -h ≤ e ∧ e ≤ h := abs_le.mp (le_refl |e|)
  have hmD : m=s*d+D := by dsimp [D]; ring
  have hpD : p=H*d+D := by dsimp [H,D]; rw [hp]; ring
  have hAD : A=m+p*D-e*d := by rw [ha,hshape]; dsimp [D]; rw [hp]; ring
  have hlow : -h-1 < D := by
    by_contra! hh
    nlinarith only [hA,hAD,mul_nonneg hp0.le (sub_nonneg.mpr hh),
      mul_nonneg hd.le (sub_nonneg.mpr heb.1),hp,congrArg (h * ·) hp,
      mul_nonneg hpos.le (show 0 ≤ m by omega),hd]
  have hupper : D < 2*H*(s+h) := by
    rcases no_straddle p d s e b T hp0 (by omega) hu hv with hleft|hright
    · change p<H*d at hleft
      nlinarith only [hleft,hpD,mul_pos hH0 (show 0<s+h by omega)]
    · change H*(d+T)<p at hright
      have hgap : H*T < D := by nlinarith only [hright,hpD]
      have hq0 : 0 < q := by
        nlinarith only [hshape,heb.1,hl,show d<p by omega,
          mul_nonneg hp0.le (show 0 ≤ s-1 by omega)]
      have hfrac : (p-e)*D < H*(s*p+e*(d+1)-m) := by
        have key := mul_lt_mul_of_pos_left hhi hH0
        have key' := mul_lt_mul_of_pos_right hgap hq0
        rw [hAD,hshape] at key
        rw [hshape] at key'
        dsimp [H] at *
        nlinarith only [key,key']
      have htar : (p-e)*D < H*(s+h)*p := by
        have hcomp : e*(d+1)-m ≤ h*p := by
          nlinarith only [mul_nonneg (show 0≤d+1 by omega) (sub_nonneg.mpr heb.2),
            mul_nonneg hpos.le (show 0≤p-(d+1) by omega),show 0≤m by omega]
        nlinarith only [hfrac,mul_nonneg hH0.le (sub_nonneg.mpr hcomp)]
      by_contra! hh
      have hD0 : 0 ≤ D := by nlinarith only [hgap,mul_pos hH0 (show 0<T by omega)]
      nlinarith only [htar,mul_nonneg hp0.le (sub_nonneg.mpr hh),
        mul_nonneg hD0 (show 0≤p-2*e by omega)]
  have hDb : |D| ≤ 4*H*(h+1) := by
    apply abs_le.mpr
    constructor
    · nlinarith only [hlow,mul_nonneg (show 0≤H-1 by omega) (show 0≤h+1 by omega),hpos]
    · nlinarith only [hupper,hH0,mul_nonneg hH0.le (show 0≤h+1-s by omega)]
  have hDb' := abs_le.mp hDb
  have hdsize : 32*(h+2)^2 < d := by
    by_contra! hh
    have hDabs : D ≤ 4*(h+2)*(h+1) := by
      nlinarith only [hDb'.2,mul_nonneg (sub_nonneg.mpr hHmax) (show 0≤h+1 by omega)]
    nlinarith only [hmD,hDabs,hscale,
      mul_nonneg hd.le (show 0≤h+2-s by omega),
      mul_nonneg (show 0≤h+2 by omega) (sub_nonneg.mpr hh),
      mul_nonneg hpos.le (sq_nonneg h),sq_nonneg h,hpos]
  have hd8 : 8*(h+2) ≤ d := by nlinarith only [hdsize,sq_nonneg h,hpos]
  have htwop : H*d ≤ 2*p := by
    nlinarith only [hpD,hDb'.1,mul_nonneg hH0.le (show 0≤d-8*(h+1) by omega)]
  have hbprod : |b| *p ≤ (h+1)*d := by
    rcases le_total 0 b with hb|hb
    · rw [abs_of_nonneg hb]
      nlinarith only [hu.2,mul_nonneg hd.le (sub_nonneg.mpr heb.2)]
    · rw [abs_of_nonpos hb]
      nlinarith only [hu.1,mul_nonneg hd.le (sub_nonneg.mpr heb.1),hd]
  have hbb : |b| *H ≤ 2*(h+1) := by
    apply le_of_mul_le_mul_right (a:=d) _ hd
    nlinarith only [hbprod,mul_nonneg (abs_nonneg b) (sub_nonneg.mpr htwop)]
  have hfinal : |b*D| < d := by
    rw [abs_mul]
    nlinarith only [hdsize,
      mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hDb),
      mul_nonneg (show 0≤h+1 by omega) (sub_nonneg.mpr hbb),hpos,sq_nonneg h]
  have hf := abs_lt.mp hfinal
  let j := H*b-e
  have huid : b*p-d*e=j*d+b*D := by rw [hpD]; dsimp [j]; ring
  have hj : j=0 ∨ j=1 := by
    by_contra! hh
    rcases lt_or_ge j 0 with hj|hj
    · nlinarith only [hu.1,huid,hf.2,mul_nonneg hd.le (show 0≤ -j-1 by omega)]
    · nlinarith only [hu.2,huid,hf.1,mul_nonneg hd.le (show 0≤j-2 by omega)]
  rcases hj with z|o
  · exact Or.inl ⟨b, by dsimp [j,H] at z; omega⟩
  · exact Or.inr ⟨b, by dsimp [j,H] at o; omega⟩

#print axioms small_step_divisibility
end GoldWeird
