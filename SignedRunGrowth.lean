import CubicBarrier

namespace GoldWeird

/-- In an integral missing-residue progression the quotient is strictly smaller
than the absolute value of its signed step. -/
theorem quotient_lt_signed_step (m p d q A s e b T : ℤ)
    (hd : 0 < d) (hdm : d < m) (hp : p = m+d)
    (hq : p < q) (ha : A = m*(p+1)-d*q)
    (ht : 1 ≤ T) (hlo : T*q ≤ A) (hhi : A < (T+1)*q)
    (he : q = s*p+e) (hne : e ≠ 0)
    (hu : 1 ≤ b*p-d*e ∧ b*p-d*e < d)
    (hv : 1 ≤ b*p-(d+T)*e ∧ b*p-(d+T)*e < d) :
    T < |e| ∧ T*(T+1) ≤ d-2 := by
  let h := |e|
  have hpos : 0 < h := abs_pos.mpr hne
  have heb : -h ≤ e ∧ e ≤ h := abs_le.mp (le_refl |e|)
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hlen : h*T ≤ d-2 := by
    rcases le_total 0 e with hh|hh
    · dsimp [h]; rw [abs_of_nonneg hh]; nlinarith only [hu.2,hv.1]
    · dsimp [h]; rw [abs_of_nonpos hh]; nlinarith only [hu.1,hv.2]
  have hsmall : h < d := by
    nlinarith only [hlen,mul_nonneg hpos.le (show 0 ≤ T-1 by omega)]
  have hs : 0 ≤ s := by
    by_contra! neg
    nlinarith only [he, hq, heb.2, hsmall, hp, hdm, hd,
      mul_nonpos_of_nonpos_of_nonneg neg.le hp0.le]
  have hpd : p ≤ (h+1)*d := by
    have x := mul_nonneg hd.le (sub_nonneg.mpr heb.2)
    have y := mul_nonneg hd.le (sub_nonneg.mpr heb.1)
    by_cases hb : b=0
    · rw [hb,zero_mul] at hu
      rcases lt_or_gt_of_ne hne with hh|hh
      · nlinarith only [hu.2,mul_nonneg hd.le (show 0 ≤ -e-1 by omega)]
      · nlinarith only [hu.1,mul_nonneg hd.le hh.le]
    · rcases lt_or_gt_of_ne hb with hh|hh
      · nlinarith only [hu.1,y,mul_nonneg hp0.le (show 0 ≤ -b-1 by omega),hd]
      · nlinarith only [hu.2,x,mul_nonneg hp0.le (show 0 ≤ b-1 by omega)]
  let D := m-s*d
  have hmD : m=s*d+D := by dsimp [D]; ring
  have hpD : p=(s+1)*d+D := by rw [hp,hmD]; ring
  have hAD : A=m+p*D-e*d := by rw [ha,he]; dsimp [D]; rw [hp]; ring
  have hTh : T < h := by
    by_contra! hlarge
    rcases no_straddle p d s e b T hp0 hs hu hv with hleft|hright
    · have hD : D ≤ 0 := by linarith only [hpD,hleft]
      have h0 : h*p < h*q := mul_lt_mul_of_pos_left hq hpos
      nlinarith only [hAD, hlo, hp, h0,
        mul_nonneg hq0.le (sub_nonneg.mpr hlarge),
        mul_nonpos_of_nonneg_of_nonpos hp0.le hD,
        mul_nonneg hd.le (sub_nonneg.mpr heb.1),
        mul_nonneg (show 0≤m by omega) (show 0≤h-1 by omega),
        congrArg (h * ·) hp]
    · have hD : (s+1)*T+1 ≤ D := by linarith only [hpD,hright]
      have hD0 : 0 < D := by
        nlinarith only [hD,mul_nonneg (show 0≤s+1 by omega) (show 0 ≤ T by omega)]
      have hsh : s<h := by
        by_contra! hle
        nlinarith only [hpD,hpd,hD0,mul_nonneg hd.le (sub_nonneg.mpr hle)]
      have hkey : (T+1-s)*p < e*(d+T+1)-m := by
        rw [he] at hhi
        nlinarith only [hhi,hAD,mul_nonneg hp0.le (sub_nonneg.mpr hD)]
      let K := h+1-s
      have hK : 1 ≤ K := by dsimp [K]; omega
      have hkp : K*p < K*d+h-2-D := by
        dsimp [K]
        nlinarith only [hkey,hmD,hlen,
          mul_nonneg (show 0≤d+T+1 by omega) (sub_nonneg.mpr heb.2),
          mul_nonneg hp0.le (sub_nonneg.mpr hlarge)]
      nlinarith only [hkp,congrArg (K * ·) hp,
        mul_nonneg (show 0≤m by omega) (show 0≤K-1 by omega), hdm,hsmall,hD0]
  exact ⟨hTh, by nlinarith only [hlen,mul_nonneg (show 0 ≤ T by omega) (show 0≤h-(T+1) by omega)]⟩

/-- The quotient bound needs only the exact three-block residue criterion. -/
theorem quotient_product_of_bad_run (m p d q A : ℤ) (hd : 0 < d)
    (hdm : d < m) (hp : p = m+d) (hq : p < q) (hn : ¬p ∣ q)
    (ha : A=m*(p+1)-d*q) (hA : q ≤ A) (bad : BadRun p q d (A/q).toNat) :
    (A/q)*(A/q+1) ≤ d-2 := by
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
  rw [htZ] at hv hf
  exact (quotient_lt_signed_step m p d q A s e b (A/q) hd hdm hp hq ha ht
    ((Int.le_ediv_iff_mul_le hq0).mp le_rfl) hf he hne hu hv).2

#print axioms quotient_product_of_bad_run

end GoldWeird
