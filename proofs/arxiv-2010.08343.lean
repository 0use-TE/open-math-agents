import OMAStatements.S_arxiv_2010_08343

-- Problem: Modules with Non-Cyclic Socle and the Extension Property
-- Credit: @0use-TE

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  have hmul : ∀ c : Fin k ⊕ Fin r → F,
      fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F) *ᵥ c =
        -((c ∘ Sum.inl) ᵥ* A) + (c ∘ Sum.inr) := fun c => by
    ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply, mul_comm]
  have hvec : ∀ x : Fin k → F,
      x ᵥ* fromCols (1 : Matrix (Fin k) (Fin k) F) A = Sum.elim x (x ᵥ* A) := fun x => by
    ext u; cases u <;> simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
  refine ⟨fun y => ⟨Sum.elim 0 y, by rw [hmul]; ext j; simp⟩, fun c => ⟨fun hc => ?_, ?_⟩⟩
  · rw [hmul, neg_add_eq_zero] at hc
    refine ⟨c ∘ Sum.inl, by rw [hvec]; ext u; cases u with
      | inl i => rfl
      | inr j => simpa [Function.comp] using congrFun hc j⟩
  · rintro ⟨x, rfl⟩
    rw [hvec, hmul]; ext j; simp
