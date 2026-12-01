import OMAStatements.S_mo_361098

universe v u

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361098.main) := by
  rintro ⟨C, inst, T₁, T₂, σ, X, Y, f, hth, hbad⟩
  apply hbad
  show (f ≫ σ.app Y) ≫ T₂.map (T₂.η.app Y) = T₂.η.app X ≫ T₂.map (f ≫ σ.app Y)
  have hηY := σ.app_η Y
  have hηX := σ.app_η X
  have hth' : f ≫ T₁.map (T₁.η.app Y) = T₁.η.app X ≫ T₁.map f := hth
  have key : σ.app Y ≫ (T₂.map (T₁.η.app Y) ≫ T₂.map (σ.app Y)) =
      T₁.map (T₁.η.app Y) ≫ (σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y)) :=
    (σ.1.naturality_assoc (T₁.η.app Y) (T₂.map (σ.app Y))).symm
  have keyf : T₁.map f ≫ (σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y)) =
      σ.app X ≫ (T₂.map f ≫ T₂.map (σ.app Y)) :=
    σ.1.naturality_assoc f (T₂.map (σ.app Y))
  calc (f ≫ σ.app Y) ≫ T₂.map (T₂.η.app Y)
      = f ≫ (σ.app Y ≫ T₂.map (T₂.η.app Y)) := Category.assoc _ _ _
    _ = f ≫ (σ.app Y ≫ T₂.map (T₁.η.app Y ≫ σ.app Y)) := by rw [← hηY]
    _ = f ≫ (σ.app Y ≫ (T₂.map (T₁.η.app Y) ≫ T₂.map (σ.app Y))) := by rw [T₂.map_comp]
    _ = f ≫ (T₁.map (T₁.η.app Y) ≫ (σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y))) := by rw [key]
    _ = (f ≫ T₁.map (T₁.η.app Y)) ≫ (σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y)) :=
          (Category.assoc _ _ _).symm
    _ = (T₁.η.app X ≫ T₁.map f) ≫ (σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y)) := by rw [hth']
    _ = T₁.η.app X ≫ (T₁.map f ≫ (σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y))) := Category.assoc _ _ _
    _ = T₁.η.app X ≫ (σ.app X ≫ (T₂.map f ≫ T₂.map (σ.app Y))) := by rw [keyf]
    _ = (T₁.η.app X ≫ σ.app X) ≫ (T₂.map f ≫ T₂.map (σ.app Y)) := (Category.assoc _ _ _).symm
    _ = T₂.η.app X ≫ (T₂.map f ≫ T₂.map (σ.app Y)) := by rw [hηX]
    _ = T₂.η.app X ≫ T₂.map (f ≫ σ.app Y) := by rw [T₂.map_comp]
