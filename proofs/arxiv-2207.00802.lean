import OMAStatements.S_arxiv_2207_00802

set_option maxHeartbeats 800000 in

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00802.main := by
  intro K _ n S hSn hdiv
  classical
  by_cases hbot : S = ⊥
  · refine ⟨0, ⟨Nat.zero_le n, ?_⟩, ?_⟩
    · rw [hbot]
      ext p
      simp [Polynomial.mem_degreeLT]
    · intro ℓ ⟨_, hℓ⟩
      by_contra hℓ0
      have h1 : (1 : Polynomial K) ∈ Polynomial.degreeLT K ℓ := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
        simpa using (by omega : (0 : ℕ) < ℓ)
      rw [← hℓ, hbot] at h1
      simpa using h1
  · obtain ⟨q, hqS, hqne⟩ := (Submodule.ne_bot_iff S).mp hbot
    have hdegbound : ∀ p ∈ S, p ≠ 0 → p.natDegree < n := by
      intro p hpS hpne
      have h := hSn hpS
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hpne] at h
      exact_mod_cast h
    set D : Set ℕ := {k | ∃ p ∈ S, p ≠ 0 ∧ p.natDegree = k} with hD
    have hDne : D.Nonempty := ⟨q.natDegree, q, hqS, hqne, rfl⟩
    have hDbdd : BddAbove D := ⟨n, fun k hk => by
      obtain ⟨p, hpS, hpne, rfl⟩ := hk
      exact (hdegbound p hpS hpne).le⟩
    set d := sSup D with hddef
    have hdD : d ∈ D := Nat.sSup_mem hDne hDbdd
    obtain ⟨q, hqS, hqne, hqd⟩ := hdD
    have hdlt : d < n := by rw [← hqd]; exact hdegbound q hqS hqne
    have hle : ∀ p ∈ S, p ≠ 0 → p.natDegree ≤ d :=
      fun p hpS hpne => le_csSup hDbdd ⟨p, hpS, hpne, rfl⟩
    have hiter : ∀ k, divX^[k] q ∈ S := by
      intro k
      induction k with
      | zero => simpa using hqS
      | succ k ih => rw [Function.iterate_succ_apply']; exact hdiv _ ih
    have hcoeff : ∀ k m, (divX^[k] q).coeff m = q.coeff (m + k) := by
      intro k
      induction k with
      | zero => intro m; simp
      | succ k ih => intro m; rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega
    have hnd : ∀ k ≤ d, (divX^[k] q).natDegree = d - k := by
      intro k hk
      induction k with
      | zero => simp [hqd]
      | succ k ih =>
        rw [Function.iterate_succ_apply', natDegree_divX_eq_natDegree_tsub_one, ih (by omega)]
        omega
    have hlcdef : ∀ p : Polynomial K, p.leadingCoeff = p.coeff p.natDegree := fun p => rfl
    have hlc : ∀ k ≤ d, (divX^[k] q).leadingCoeff = q.leadingCoeff := by
      intro k hk
      rw [hlcdef, hnd k hk, hcoeff, Nat.sub_add_cancel hk, ← hqd, ← hlcdef]
    have ha : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
    have hone : (1 : Polynomial K) ∈ S := by
      have hcd : divX^[d] q = C q.leadingCoeff := by
        have h0 : (divX^[d] q).natDegree = 0 := by
          rw [hnd d (le_refl d), Nat.sub_self]
        rw [eq_C_of_natDegree_eq_zero h0]
        congr 1
        rw [hcoeff, Nat.zero_add, ← hqd, ← hlcdef]
      have hmem : divX^[d] q ∈ S := hiter d
      rw [hcd] at hmem
      have h1 : (1 : Polynomial K) = q.leadingCoeff⁻¹ • C q.leadingCoeff := by
        rw [smul_eq_C_mul, ← C_mul, inv_mul_cancel₀ ha, C_1]
      rw [h1]
      exact S.smul_mem _ hmem
    have hmono : ∀ k, k ≤ d → (X : Polynomial K) ^ k ∈ S := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          simpa using hone
        · have hndq' : (divX^[d - k] q).natDegree = k := by
            rw [hnd (d - k) (by omega)]
            omega
          have hq'S : divX^[d - k] q ∈ S := hiter (d - k)
          have hqne' : divX^[d - k] q ≠ 0 := by
            intro h
            rw [h, natDegree_zero] at hndq'
            omega
          have hlcq' : (divX^[d - k] q).leadingCoeff = q.leadingCoeff := hlc (d - k) (by omega)
          have hdeg : (divX^[d - k] q - C q.leadingCoeff * (X : Polynomial K) ^ k).degree <
              (k : WithBot ℕ) := by
            have hd1 : (divX^[d - k] q).degree = (k : WithBot ℕ) := by
              rw [Polynomial.degree_eq_natDegree hqne', hndq']
            have hd2 : (C q.leadingCoeff * (X : Polynomial K) ^ k).degree = (k : WithBot ℕ) :=
              Polynomial.degree_C_mul_X_pow k ha
            have hlc2 : (C q.leadingCoeff * (X : Polynomial K) ^ k).leadingCoeff =
                q.leadingCoeff := by
              rw [leadingCoeff_C_mul_X_pow]
            exact degree_sub_lt_left (hd1.trans hd2.symm) hqne' (hlcq'.trans hlc2.symm) |>.trans_eq hd1
          have hrS : divX^[d - k] q - C q.leadingCoeff * (X : Polynomial K) ^ k ∈ S := by
            set r := divX^[d - k] q - C q.leadingCoeff * (X : Polynomial K) ^ k with hr
            have hrnd : r.natDegree < k := by
              by_cases hr0 : r = 0
              · rw [hr0, natDegree_zero]; omega
              · have h2 := hdeg
                rw [Polynomial.degree_eq_natDegree hr0] at h2
                exact WithBot.coe_lt_coe.mp h2
            rw [Polynomial.as_sum_range_C_mul_X_pow r]
            apply S.sum_mem
            intro i hi
            rw [Finset.mem_range] at hi
            rw [← smul_eq_C_mul]
            apply S.smul_mem
            exact ih i (by omega) (by omega)
          have hca : C q.leadingCoeff * (X : Polynomial K) ^ k ∈ S := by
            have : divX^[d - k] q - (divX^[d - k] q - C q.leadingCoeff * (X : Polynomial K) ^ k) =
                C q.leadingCoeff * (X : Polynomial K) ^ k := by ring
            rw [← this]
            exact S.sub_mem hq'S hrS
          have h1 : (X : Polynomial K) ^ k =
              q.leadingCoeff⁻¹ • (C q.leadingCoeff * (X : Polynomial K) ^ k) := by
            rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
          rw [h1]
          exact S.smul_mem _ hca
    refine ⟨d + 1, ⟨by omega, ?_⟩, ?_⟩
    · apply le_antisymm
      · intro p hpS
        rw [Polynomial.mem_degreeLT]
        by_cases hp0 : p = 0
        · rw [hp0, degree_zero]
          exact WithBot.bot_lt_coe (d + 1)
        · rw [Polynomial.degree_eq_natDegree hp0]
          have h3 : p.natDegree < d + 1 := by
            have := hle p hpS hp0
            omega
          exact_mod_cast h3
      · intro p hp
        rw [Polynomial.mem_degreeLT] at hp
        by_cases hp0 : p = 0
        · rw [hp0]
          exact S.zero_mem
        · have hpnd : p.natDegree ≤ d := by
            rw [Polynomial.degree_eq_natDegree hp0] at hp
            have h2 : p.natDegree < d + 1 := by exact_mod_cast hp
            omega
          rw [Polynomial.as_sum_range_C_mul_X_pow p]
          apply S.sum_mem
          intro i hi
          rw [Finset.mem_range] at hi
          rw [← smul_eq_C_mul]
          exact S.smul_mem _ (hmono i (by omega))
    · intro ℓ ⟨_, hℓ⟩
      by_contra hne
      have h1 : q ∈ Polynomial.degreeLT K ℓ := by rw [← hℓ]; exact hqS
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hqne, hqd] at h1
      have h1' : d < ℓ := by exact_mod_cast h1
      by_cases hℓ' : ℓ ≤ d + 1
      · omega
      · have hX : (X : Polynomial K) ^ (d + 1) ∈ Polynomial.degreeLT K ℓ := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
          exact_mod_cast (by omega : d + 1 < ℓ)
        rw [← hℓ] at hX
        have hXne : (X : Polynomial K) ^ (d + 1) ≠ 0 :=
          pow_ne_zero (d + 1) Polynomial.X_ne_zero
        have := hle _ hX hXne
        rw [Polynomial.natDegree_X_pow] at this
        omega
