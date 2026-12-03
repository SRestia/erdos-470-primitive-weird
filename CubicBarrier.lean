import BadRun

namespace GoldWeird

/-- An integer affine function in the missing residue interval cannot straddle
the rational point p/(s+1).  This version is entirely division-free. -/
theorem no_straddle (p d s e b T : ℤ) (hp : 0 < p) (hs : 0 ≤ s)
    (h0 : 1 ≤ b*p-d*e ∧ b*p-d*e < d)
    (h1 : 1 ≤ b*p-(d+T)*e ∧ b*p-(d+T)*e < d) :
    p < (s+1)*d ∨ (s+1)*(d+T) < p := by
  by_contra! h
  have hw : 0 < s+1 := by omega
  let l := (s+1)*b-e
  have hmid : 0 < p*l ∧ p*l < (s+1)*d := by
    dsimp [l]
    rcases le_total 0 e with he|he
    · constructor
      · nlinarith only [mul_pos hw (show 0 < b*p-(d+T)*e by omega),
          mul_nonneg he (sub_nonneg.mpr h.2)]
      · nlinarith only [mul_pos hw (sub_pos.mpr h0.2),
          mul_nonneg he (sub_nonneg.mpr h.1)]
    · constructor
      · nlinarith only [mul_pos hw (show 0 < b*p-d*e by omega),
          mul_nonneg (neg_nonneg.mpr he) (sub_nonneg.mpr h.1)]
      · nlinarith only [mul_pos hw (sub_pos.mpr h1.2),
          mul_nonneg (neg_nonneg.mpr he) (sub_nonneg.mpr h.2)]
  have hl : 0 < l := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le bad)) hmid.1
  have hl1 : 1 ≤ l := by omega
  nlinarith only [hmid.2,h.1,mul_nonneg hp.le (sub_nonneg.mpr hl1)]


private theorem scale_estimates (m p d q A s e b T L : ℤ)
    (hm : 0 < m) (hd : 0 < d) (hdm : d < m) (hp : p=m+d)
    (hq : p < q) (ha : A=m*(p+1)-d*q) (hA : m*L^2 ≤ A)
    (hL : 2 ≤ L) (hcube : m ≤ L^3)
    (ht : 1 ≤ T) (hf : A < (T+1)*q)
    (he : q=s*p+e) (hne : e ≠ 0) (hu : 1 ≤ b*p-d*e ∧ b*p-d*e < d)
    (hv : 1 ≤ b*p-(d+T)*e ∧ b*p-(d+T)*e < d) :
    |e| ≤ 4*L ∧ 1 ≤ s ∧ s ≤ |e| +1 ∧ |e| *T ≤ d-2 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have he0 : 0 < |e| := abs_pos.mpr hne
  have ebd := abs_le.mp (le_refl |e|)
  have hlen : |e| *T ≤ d-2 := by
    rcases le_total 0 e with hh|hh
    · rw [abs_of_nonneg hh]; nlinarith only [hu.2,hv.1]
    · rw [abs_of_nonpos hh]; nlinarith only [hu.1,hv.2]
  have hsmall : |e| < d := by
    nlinarith only [hlen,mul_nonneg he0.le (show 0 ≤ T-1 by omega)]
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (by omega))) hA
  have hqa : d*q < m*(p+1) := by omega
  have hmain : |e| *A < 4*m^2 := by
    have hh : A < 2*T*q := by
      nlinarith only [hf,mul_nonneg (show 0 ≤ T-1 by omega) hq0.le]
    nlinarith only [mul_pos he0 (sub_pos.mpr hh),
      mul_nonneg hq0.le (show 0 ≤ d-|e| *T by omega), hqa,
      mul_nonneg hm.le (show 0 ≤ 2*m-(p+1) by omega)]
  have h4 : |e| ≤ 4*L := by
    by_contra! hh
    have zz : |e| * L^2 ≤ 4*m := by
      apply le_of_lt
      apply lt_of_mul_lt_mul_right (?_ : (|e| * L^2)*m < 4*m*m) hm.le
      nlinarith only [hmain,mul_nonneg he0.le (sub_nonneg.mpr hA)]
    nlinarith only [zz,hcube,mul_pos (sub_pos.mpr hh) (sq_pos_of_pos (show 0<L by omega))]
  have hpd : p ≤ (|e| +1)*d := by
    have x := mul_nonneg hd.le (sub_nonneg.mpr ebd.2)
    have y := mul_nonneg hd.le (sub_nonneg.mpr ebd.1)
    by_cases hb : b=0
    · rw [hb,zero_mul] at hu
      rcases lt_or_gt_of_ne hne with hh|hh
      · nlinarith only [hu.2,mul_nonneg hd.le (show 0 ≤ -e-1 by omega)]
      · nlinarith only [hu.1,mul_nonneg hd.le hh.le]
    · rcases lt_or_gt_of_ne hb with hh|hh
      · nlinarith only [hu.1,y,mul_nonneg hp0.le (show 0 ≤ -b-1 by omega),hd]
      · nlinarith only [hu.2,x,mul_nonneg hp0.le (show 0 ≤ b-1 by omega)]
  have hqsmall : q < (|e| +1)*p := by
    apply lt_of_mul_lt_mul_right (?_ : q*d < ((|e| +1)*p)*d) hd.le
    nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hpd),hqa,
      mul_nonneg (show 0 ≤ p-m-1 by omega) hp0.le,show m < p by omega]
  have hs : 1 ≤ s := by
    by_contra! hh
    nlinarith only [he, mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) hp0.le,
      ebd.2, hsmall, show d < q by omega]
  have hs' : s ≤ |e| +1 := by
    by_contra! hh
    nlinarith only [mul_nonneg hp0.le (show 0 ≤ s-(|e| +2) by omega),he,hqsmall,
      ebd.1,hsmall,show d < p by omega]
  exact ⟨h4,hs,hs',hlen⟩


/-- Explicit finite cubic-scale bound for every affine missing-residue run. -/
theorem cubic_of_segment (m p d q A s e b T L : ℤ)
    (hm : 0 < m) (hd : 0 < d) (hdm : d < m) (hp : p=m+d)
    (hq : p < q) (ha : A=m*(p+1)-d*q)
    (hL : 2 ≤ L) (hLm : 2*(L+1) ≤ m) (hcube : m ≤ L^3)
    (ht : 1 ≤ T) (hf : A < (T+1)*q)
    (he : q=s*p+e) (hne : e ≠ 0) (hu : 1 ≤ b*p-d*e ∧ b*p-d*e < d)
    (hv : 1 ≤ b*p-(d+T)*e ∧ b*p-(d+T)*e < d) :
    A ≤ m*(L^2+8*L) := by
  have hL0 : 0 < L := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  by_cases hA : m*L^2 ≤ A
  swap
  · nlinarith only [hA,mul_pos hm hL0]
  obtain ⟨h4,hs,hs',hlen⟩ := scale_estimates m p d q A s e b T L hm hd hdm hp hq
    ha hA hL hcube ht hf he hne hu hv
  have eb := abs_le.mp h4
  have hAeq : A = p*(m-s*d)+m-d*e := by rw [ha,he]; ring
  by_cases hz : m ≤ s*d
  · nlinarith only [hAeq, mul_nonpos_of_nonneg_of_nonpos hp0.le (sub_nonpos.mpr hz),
      mul_nonneg hd.le (sub_nonneg.mpr eb.1),mul_nonneg (show 0 ≤ 4*L by omega)
        (show 0 ≤ m-d by omega), mul_nonneg hm.le (sq_nonneg L),mul_nonneg hm.le
        (show 0 ≤ 4*L-1 by omega)]
  have hqcap : q ≤ (s+1)*m+4*L := by
    nlinarith only [he,hz,eb.2,congrArg (s*·) hp]
  have hleft := no_straddle p d s e b T hp0 (by omega) hu hv
  have hright : (s+1)*(d+T)<p := by
    rcases hleft with h|h
    · exfalso; nlinarith only [h,hz,hp]
    · exact h
  have hspos : 0<s+1 := by omega
  have hsecond : A < (s+1)*q+(e-s)*m := by
    have hrel : (s+1)*m*(p+1)-p*q=A+(s-e)*m := by
      rw [ha,he,hp]; ring
    nlinarith only [hrel,mul_pos hq0 (sub_pos.mpr hright),
      mul_pos hspos (sub_pos.mpr hf),congrArg ((s+1)*·) ha]
  by_cases hsL : s ≤ L
  · have hmul : (s+1)*q ≤ (s+1)*((s+1)*m+4*L) :=
      mul_le_mul_of_nonneg_left hqcap hspos.le
    have hsquare : s^2 ≤ L^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsL) (show 0≤L+s by omega)]
    have hterm : s^2+s+1+e ≤ L^2+6*L := by omega
    have herr : (s+1)*(4*L) ≤ 2*L*m := by
      nlinarith only [mul_nonneg hL0.le (show 0 ≤ m-2*(s+1) by omega)]
    nlinarith only [hsecond,hmul,herr,mul_nonneg hm.le (sub_nonneg.mpr hterm)]
  · have hsL' : L < s := by omega
    have htlen : (s-1)*T < d := by
      nlinarith only [hlen,mul_nonneg (show 0≤(T:ℤ) by omega)
        (show 0 ≤ |e| -(s-1) by omega)]
    have hpre : s*A < m*(p+1)+(s-1)*q := by
      nlinarith only [mul_pos (show 0<s-1 by omega) (sub_pos.mpr hf),
        mul_pos hq0 (sub_pos.mpr htlen),ha]
    have hdL : d ≤ L^2 := by
      by_contra! hh
      nlinarith only [hz,hcube,mul_pos (sub_pos.mpr hh) hL0,
        mul_nonneg hd.le (show 0 ≤ s-L by omega)]
    have hsM : m ≤ s*L^2 := by
      nlinarith only [hcube,mul_nonneg (sq_nonneg L) (show 0 ≤ s-L by omega)]
    have hds : d ≤ s*L := by
      nlinarith only [hdL,mul_nonneg hL0.le (show 0 ≤ s-L by omega)]
    have hpbd : p+1 ≤ s*(L^2+L+1) := by
      nlinarith only [hp,hsM,hds,hs]
    have hqbd : q ≤ (5*L+2)*m := by
      nlinarith only [hqcap,mul_nonneg hm.le (show 0≤4*L+1-s by omega),
        mul_nonneg hL0.le (show 0 ≤ m-4 by omega)]
    apply le_of_lt
    apply lt_of_mul_lt_mul_left (?_ : s*A < s*(m*(L^2+8*L))) (by omega)
    nlinarith only [hpre,mul_nonneg hm.le (sub_nonneg.mpr hpbd),
      mul_nonneg (show 0 ≤ s-1 by omega) (sub_nonneg.mpr hqbd),
      mul_nonneg (mul_nonneg (show 0≤s by omega) hm.le) (show 0≤2*L-3 by omega),
      mul_nonneg hm.le (show 0≤5*L+2 by omega)]

/-- The hypothesis is precisely the necessary missing-residue condition on A/q. -/
theorem cubic_of_bad_run (m p d q A L : ℤ) (hm : 0<m) (hd : 0<d)
    (hdm : d<m) (hp : p=m+d) (hq : p<q) (hn : ¬ p∣q)
    (ha : A=m*(p+1)-d*q) (hA : q≤A)
    (hL : 2≤L) (hLm : 2*(L+1)≤m) (hcube : m≤L^3)
    (bad : BadRun p q d (A/q).toNat) :
    A ≤ m*(L^2+8*L) := by
  have hq0 : 0<q := by omega
  let T := (A/q).toNat
  have ht : 1≤A/q := (Int.le_ediv_iff_mul_le hq0).mpr (by simpa using hA)
  have htN : 1≤T := by dsimp [T]; omega
  have htZ : (T:ℤ)=A/q := by dsimp [T]; omega
  have hf : A<((T:ℤ)+1)*q := htZ ▸ Int.lt_ediv_add_one_mul_self A hq0
  obtain ⟨e,s,b,he,hr⟩ := run_linear (by omega) htN bad
  have hu : 1≤b*p-d*e ∧ b*p-d*e<d := by
    have h := bad 0 (by omega)
    rw [hr 0 (by omega)] at h
    simpa using h
  have hv : 1≤b*p-(d+(T:ℤ))*e ∧ b*p-(d+(T:ℤ))*e<d := by
    have h := bad T (le_refl _)
    rw [hr T (le_refl _)] at h
    simpa only [add_mul,sub_sub] using h
  have hne : e≠0 := by
    intro hz
    exact hn ⟨s,by simpa [hz,mul_comm] using he⟩
  exact cubic_of_segment m p d q A s e b T L hm hd hdm hp hq ha hL hLm hcube
    (by omega) hf he hne hu hv

#print axioms cubic_of_bad_run
end GoldWeird
