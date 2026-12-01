import OMAStatements.S_arxiv_2609_20071

open OMA.S_arxiv_2609_20071

private def U : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 2

private lemma cardU : U.card = 15 := by
  rw [U, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private noncomputable def pairs : Fin 15 → Finset (Fin 6) :=
  fun i => ↑(U.equivFin.symm (Fin.cast cardU.symm i))

private lemma pairs_mem (i : Fin 15) : pairs i ∈ U :=
  (U.equivFin.symm (Fin.cast cardU.symm i)).2

private lemma pairs_inj : ∀ a b : Fin 15, pairs a = pairs b → a = b := by
  intro a b hab
  have h1 : U.equivFin.symm (Fin.cast cardU.symm a) = U.equivFin.symm (Fin.cast cardU.symm b) :=
    Subtype.ext hab
  have h2 : Fin.cast cardU.symm a = Fin.cast cardU.symm b := U.equivFin.symm.injective h1
  exact Fin.cast_injective _ h2

private noncomputable def Scon (q : ℕ) : Fin (15 + q) → Finset (Fin 6) :=
  fun i => if h : (i : ℕ) < 15 then pairs ⟨i, h⟩ else {0}

private lemma Scon_rect (q : ℕ) : RectangleFree (Scon q) := by
  intro i j hne
  simp only [Scon]
  split_ifs
  · rename_i hi hj
    by_contra hc
    push_neg at hc
    have hp := Finset.mem_powersetCard.1 (pairs_mem ⟨i, hi⟩)
    have hq := Finset.mem_powersetCard.1 (pairs_mem ⟨j, hj⟩)
    have hAB : pairs ⟨i, hi⟩ ∩ pairs ⟨j, hj⟩ = pairs ⟨i, hi⟩ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hp.2]; omega)
    have hBA : pairs ⟨i, hi⟩ ∩ pairs ⟨j, hj⟩ = pairs ⟨j, hj⟩ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hq.2]; omega)
    rw [hAB] at hBA
    have hvv := pairs_inj (⟨i, hi⟩ : Fin 15) (⟨j, hj⟩ : Fin 15) hBA
    exact hne (Fin.ext (congrArg (fun x : Fin 15 => (x : ℕ)) hvv))
  · rename_i hi hj
    calc (pairs ⟨i, hi⟩ ∩ ({0} : Finset (Fin 6))).card
        ≤ ({0} : Finset (Fin 6)).card := Finset.card_le_card Finset.inter_subset_right
      _ = 1 := Finset.card_singleton _
  · rename_i hi hj
    calc (({0} : Finset (Fin 6)) ∩ pairs ⟨j, hj⟩).card
        ≤ ({0} : Finset (Fin 6)).card := Finset.card_le_card Finset.inter_subset_left
      _ = 1 := Finset.card_singleton _
  · simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20071.main := by
  refine ⟨?_, ?_⟩
  · intro m S hS
    have key : ∑ i : Fin m, Nat.choose ((S i).card) 2 ≤ 15 := by
      have hcard : (Finset.univ.sigma (fun i : Fin m => (S i).powersetCard 2)).card
          = ∑ i : Fin m, Nat.choose ((S i).card) 2 := by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun i _ => Finset.card_powersetCard 2 (S i)
      have hmaps : Set.MapsTo (fun x : (Σ i : Fin m, Finset (Fin 6)) => x.2)
          ↑(Finset.univ.sigma (fun i : Fin m => (S i).powersetCard 2))
          ↑((Finset.univ : Finset (Fin 6)).powersetCard 2) := by
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
          Finset.mem_powersetCard] at hx ⊢
        exact ⟨Finset.Subset.trans hx.1 (Finset.subset_univ _), hx.2⟩
      have hinj : Set.InjOn (fun x : (Σ i : Fin m, Finset (Fin 6)) => x.2)
          ↑(Finset.univ.sigma (fun i : Fin m => (S i).powersetCard 2)) := by
        intro x hx y hy hxy
        obtain ⟨i, p⟩ := x
        obtain ⟨j, q⟩ := y
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
          Finset.mem_powersetCard] at hx hy
        have hxy' : p = q := hxy
        have hij : i = j := by
          by_contra hne
          have h1 := hS hne
          have hsub : p ⊆ S i ∩ S j := by
            intro a ha
            exact Finset.mem_inter.2 ⟨hx.1 ha, hy.1 (hxy' ▸ ha)⟩
          have h2 : p.card ≤ (S i ∩ S j).card := Finset.card_le_card hsub
          omega
        subst hij
        subst hxy'
        rfl
      calc ∑ i : Fin m, Nat.choose ((S i).card) 2
          = (Finset.univ.sigma (fun i : Fin m => (S i).powersetCard 2)).card := hcard.symm
        _ ≤ ((Finset.univ : Finset (Fin 6)).powersetCard 2).card :=
            Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 15 := cardU
    have hle6 : ∀ i : Fin m, (S i).card ≤ 6 := fun i => by
      calc (S i).card ≤ (Finset.univ : Finset (Fin 6)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 6 := by rw [Finset.card_univ, Fintype.card_fin]
    have hb1 : ∀ k ∈ Finset.range 7, k ≤ 1 + Nat.choose k 2 := by decide
    have hb2 : ∀ k ∈ Finset.range 7, 2 * k ≤ 3 + Nat.choose k 2 := by decide
    have e1 : ∑ i : Fin m, (S i).card ≤ m + 15 := by
      have h1 : ∑ i : Fin m, (S i).card ≤ ∑ i : Fin m, (1 + Nat.choose ((S i).card) 2) :=
        Finset.sum_le_sum fun i _ => hb1 _ (Finset.mem_range.2 (by have := hle6 i; omega))
      have h2 : ∑ i : Fin m, (1 + Nat.choose ((S i).card) 2)
          = m + ∑ i : Fin m, Nat.choose ((S i).card) 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        omega
      omega
    have e2 : 2 * (∑ i : Fin m, (S i).card) ≤ 3 * m + 15 := by
      have h1 : 2 * (∑ i : Fin m, (S i).card) = ∑ i : Fin m, 2 * (S i).card :=
        Finset.mul_sum _ _ _
      have h2 : ∑ i : Fin m, 2 * (S i).card ≤ ∑ i : Fin m, (3 + Nat.choose ((S i).card) 2) :=
        Finset.sum_le_sum fun i _ => hb2 _ (Finset.mem_range.2 (by have := hle6 i; omega))
      have h3 : ∑ i : Fin m, (3 + Nat.choose ((S i).card) 2)
          = 3 * m + ∑ i : Fin m, Nat.choose ((S i).card) 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        omega
      omega
    exact ⟨e1, e2⟩
  · intro q
    refine ⟨Scon q, Scon_rect q, ?_⟩
    rw [Fin.sum_univ_add]
    have h1 : ∀ i : Fin 15, (Scon q (Fin.castAdd q i)).card = 2 := by
      intro i
      have hlt : ((Fin.castAdd q i : Fin (15 + q)) : ℕ) < 15 := by
        rw [Fin.val_castAdd]
        exact i.isLt
      simp only [Scon]
      rw [dif_pos hlt]
      exact (Finset.mem_powersetCard.1 (pairs_mem ⟨_, hlt⟩)).2
    have h2 : ∀ i : Fin q, (Scon q (Fin.natAdd 15 i)).card = 1 := by
      intro i
      have hge : ¬ (((Fin.natAdd 15 i : Fin (15 + q)) : ℕ) < 15) := by
        rw [Fin.val_natAdd]
        omega
      simp only [Scon]
      rw [dif_neg hge]
      simp
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
    omega
