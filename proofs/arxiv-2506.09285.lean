import OMAStatements.S_arxiv_2506_09285
-- Credit: @Oceanswave

/-!
Descent of the Dixmier and weakly Dixmier properties from nonempty full matrix
algebras via entrywise lifting, and from direct products via componentwise
lifting paired with the identity on the complementary factor.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09285.main := by
  intro K A B _ _ _ _ _ n hn
  let i0 : Fin n := ⟨0, hn⟩
  let mapM (f : A →ₐ[K] A) : Matrix (Fin n) (Fin n) A →ₐ[K] Matrix (Fin n) (Fin n) A :=
    { toFun := fun M => M.map f
      map_one' := by
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.map_apply, Matrix.one_apply_eq, map_one]
        · simp only [Matrix.map_apply, Matrix.one_apply_ne h, map_zero]
      map_mul' := fun _ _ => Matrix.map_mul
      map_zero' := by ext i j; simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
      map_add' := fun _ _ => by ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
      commutes' := fun r => Matrix.map_algebraMap r f (map_zero f) (f.commutes r) }
  let fL (f : A →ₐ[K] A) := (f.comp (AlgHom.fst K A B)).prod (AlgHom.snd K A B)
  let gR (g : B →ₐ[K] B) := (AlgHom.fst K A B).prod (g.comp (AlgHom.snd K A B))
  have hMsurj : ∀ {f : A →ₐ[K] A}, Function.Surjective (mapM f) → Function.Surjective f :=
    fun h y => by
      obtain ⟨M, hM⟩ := h (Matrix.of fun _ _ => y)
      exact ⟨M i0 i0, congr_fun (congr_fun hM i0) i0⟩
  have hLsurj : ∀ {f : A →ₐ[K] A}, Function.Surjective (fL f) → Function.Surjective f :=
    fun h y => by obtain ⟨⟨x, _⟩, hx⟩ := h (y, 0); exact ⟨x, congr_arg Prod.fst hx⟩
  have hRsurj : ∀ {g : B →ₐ[K] B}, Function.Surjective (gR g) → Function.Surjective g :=
    fun h y => by obtain ⟨⟨_, x⟩, hx⟩ := h (0, y); exact ⟨x, congr_arg Prod.snd hx⟩
  refine ⟨fun hD f => ⟨fun x y hxy =>
      congr_fun (congr_fun ((hD (mapM f)).1 (show mapM f (Matrix.of fun _ _ => x) =
        mapM f (Matrix.of fun _ _ => y) by ext i j; exact hxy)) i0) i0,
      hMsurj (hD (mapM f)).2⟩,
    fun hW f hf => hMsurj (hW (mapM f) fun M N hMN => by
      ext i j; exact hf (congr_fun (congr_fun hMN i) j)),
    fun hD => ⟨fun f => ⟨fun x y hxy =>
        congr_arg Prod.fst ((hD (fL f)).1 (Prod.ext hxy rfl : fL f (x, 0) = fL f (y, 0))),
        hLsurj (hD (fL f)).2⟩,
      fun g => ⟨fun x y hxy =>
        congr_arg Prod.snd ((hD (gR g)).1 (Prod.ext rfl hxy : gR g (0, x) = gR g (0, y))),
        hRsurj (hD (gR g)).2⟩⟩,
    fun hW => ⟨fun f hf => hLsurj (hW (fL f) fun p q h => by
        have h' : (f p.1, p.2) = (f q.1, q.2) := h
        exact Prod.ext (hf (Prod.mk.inj h').1) (Prod.mk.inj h').2),
      fun g hg => hRsurj (hW (gR g) fun p q h => by
        have h' : (p.1, g p.2) = (q.1, g q.2) := h
        exact Prod.ext (Prod.mk.inj h').1 (hg (Prod.mk.inj h').2))⟩⟩
