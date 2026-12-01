import OMAStatements.S_mo_322986

open OMA.S_mo_322986

/-- Linear functional `z ↦ ∑ j, v j * z j`. -/
def dotL (d : ℕ) (v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ j, v j * z j
  map_add' x y := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

theorem OMA.solution : type_of% @OMA.S_mo_322986.main := by
  intro d n X Y
  constructor
  · intro hY
    simp only [upperOrthant, Set.mem_setOf_eq, not_exists, not_and] at hY
    set K : Set (Fin d → ℝ) := {w | ∀ j, 0 ≤ w j} with hK
    have hKconv : Convex ℝ K := by
      intro x hx y hy a b ha hb hab
      intro j
      simp only [hK, Set.mem_setOf_eq] at hx hy ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hx j, hy j, ha, hb, hab]
    have hKclosed : IsClosed K := by
      have hKeq : K = ⋂ j, {w : Fin d → ℝ | (0:ℝ) ≤ w j} := by
        ext w; simp [hK]
      rw [hKeq]
      exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
    set C := convexHull ℝ (Set.range X) with hC
    have hCcomp : IsCompact C := (Set.finite_range X).isCompact_convexHull ℝ
    have hCconv : Convex ℝ C := convex_convexHull ℝ _
    set s := (fun x => Y - x) '' C with hs
    have hscomp : IsCompact s := hCcomp.image (continuous_const.sub continuous_id)
    have hsconv : Convex ℝ s := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      obtain ⟨x₁, hx₁, rfl⟩ := hz₁
      obtain ⟨x₂, hx₂, rfl⟩ := hz₂
      refine ⟨a • x₁ + b • x₂, hCconv hx₁ hx₂ ha hb hab, ?_⟩
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show a * (Y j - x₁ j) + b * (Y j - x₂ j) = (a + b) * Y j - (a * x₁ j + b * x₂ j) from by ring,
        hab, one_mul]
    have hdisj : Disjoint s K := by
      rw [Set.disjoint_iff]
      intro z hz
      obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨x, hxC, rfl⟩ := hz1
      have hle : x ≤ Y := by
        intro j
        have h2 := hz2 j
        simp only [hK, Set.mem_setOf_eq, Pi.sub_apply] at h2
        linarith
      exact hY x hxC hle
    obtain ⟨f, u, w, hu, huw, hw⟩ :=
      geometric_hahn_banach_compact_closed hsconv hscomp hKconv hKclosed hdisj
    have h0K : (0 : Fin d → ℝ) ∈ K := by intro j; simp [hK]
    have hw0 : w < f 0 := hw 0 h0K
    rw [map_zero] at hw0
    have hfY : ∀ x ∈ C, f Y < f x := by
      intro x hx
      have h1 := hu (Y - x) ⟨x, hx, rfl⟩
      rw [map_sub] at h1
      linarith
    have hrep : ∀ z : Fin d → ℝ, f z = ∑ j, f (Pi.single j (1 : ℝ)) * z j := by
      intro z
      calc f z = f (∑ j, Pi.single j (z j)) := by rw [Finset.univ_sum_single]
        _ = ∑ j, f (Pi.single j (z j)) := map_sum _ _ _
        _ = ∑ j, f (Pi.single j (1 : ℝ)) * z j := by
            apply Finset.sum_congr rfl
            intro j _
            have hsing : Pi.single j (z j) = z j • Pi.single j (1 : ℝ) := by
              ext k
              simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              split_ifs <;> ring
            rw [hsing, map_smul, smul_eq_mul, mul_comm]
    refine ⟨fun j => f (Pi.single j (1 : ℝ)), ?_, ?_⟩
    · intro j
      by_contra hneg
      push_neg at hneg
      set e : Fin d → ℝ := Pi.single j (1 : ℝ) with he
      have hne : f e ≠ 0 := ne_of_lt hneg
      set t := max 0 ((w - 1) / f e) + 1 with ht
      have htpos : (0:ℝ) ≤ t := by
        have := le_max_left 0 ((w - 1) / f e)
        linarith
      have hmem : t • e ∈ K := by
        intro k
        simp only [hK, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, he, Pi.single_apply]
        split_ifs <;> positivity
      have hb := hw _ hmem
      rw [map_smul, smul_eq_mul] at hb
      have hle : t * f e ≤ w - 1 := by
        have h1 : (w - 1) / f e ≤ t - 1 := by
          have := le_max_right 0 ((w - 1) / f e)
          linarith
        calc t * f e ≤ ((w - 1) / f e + 1) * f e := mul_le_mul_of_nonpos_right (by linarith) hneg.le
          _ = (w - 1) + f e := by rw [add_mul, div_mul_cancel₀ _ hne, one_mul]
          _ ≤ w - 1 := by linarith
      linarith
    · intro i
      have hXi : X i ∈ C := subset_convexHull ℝ _ (Set.mem_range_self i)
      have h := hfY (X i) hXi
      rw [hrep Y, hrep (X i)] at h
      exact h
  · intro ⟨v, hv, hlt⟩
    intro hY
    simp only [upperOrthant, Set.mem_setOf_eq] at hY
    obtain ⟨x, hxC, hxY⟩ := hY
    have h1 : ∑ j, v j * x j ≤ ∑ j, v j * Y j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hxY j) (hv j)
    have hdot : ∀ z : Fin d → ℝ, (dotL d v) z = ∑ j, v j * z j := fun z => rfl
    have hsub : Set.range X ⊆ (dotL d v) ⁻¹' Set.Ioi ((dotL d v) Y) := by
      rintro z ⟨i, rfl⟩
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact hlt i
    have hconv : Convex ℝ ((dotL d v) ⁻¹' Set.Ioi ((dotL d v) Y)) := (convex_Ioi _).linear_preimage _
    have h2 : (dotL d v) Y < (dotL d v) x := convexHull_min hsub hconv hxC
    rw [hdot Y, hdot x] at h2
    linarith
