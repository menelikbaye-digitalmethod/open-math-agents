import OMAStatements.S_arxiv_2603_08311

open OMA.S_arxiv_2603_08311

private theorem diffusion_combo {n : ℕ} (S A B : Mat n) (s t : ℝ) (k l : Fin n) :
    diffusion S (s • A + t • B) k l =
      s * diffusion S A k l + t * diffusion S B k l := by
  simp [diffusion, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.mul_add]
  ring

private theorem flipSign {n : ℕ} {E : Fin n → Fin n → Prop} {S A B : Mat n}
    (ha : compatible S A) (fa : full E A) (hb : compatible S B)
    (fb : ∀ k l, ¬ E l k → B k l = 0) (i j : Fin n) (hz : B i j = 0) :
    ∃ C, compatible S C ∧ full E C ∧ C i j = -A i j := by
  let ratios := fun kl : Fin n × Fin n => A kl.1 kl.2 / B kl.1 kl.2
  let diag := fun k : Fin n => diffusion S A k k / diffusion S B k k
  obtain ⟨u, hu⟩ := (Set.finite_range ratios).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range diag).bddAbove
  let r := max u v + 1
  have hentry (k l : Fin n) : A k l / B k l < r :=
    lt_of_le_of_lt (hu ⟨(k,l), rfl⟩) (by dsimp [r]; linarith [le_max_left u v])
  have hdiag (k : Fin n) : diffusion S A k k < r * diffusion S B k k := by
    apply (div_lt_iff₀ (hb.1 k)).mp
    exact lt_of_le_of_lt (hv ⟨k,rfl⟩) (by dsimp [r]; linarith [le_max_right u v])
  refine ⟨r • B + (-1 : ℝ) • A, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k
    rw [diffusion_combo]
    linarith [hdiag k]
  · intro k l hkl
    rw [diffusion_combo, hb.2 k l hkl, ha.2 k l hkl]
    ring
  · intro k l
    change r * B k l + -1 * A k l ≠ 0 ↔ E l k
    constructor
    · contrapose!
      intro h
      have hA : A k l = 0 := not_ne_iff.mp (fun hn => h ((fa k l).mp hn))
      simp [fb k l h, hA]
    · intro he h
      by_cases hB : B k l = 0
      · exact (fa k l).mpr he (by simpa [hB] using h)
      · have eq : A k l / B k l = r := (div_eq_iff hB).mpr (by linarith)
        exact (ne_of_lt (hentry k l)) eq
  · change r * B i j + -1 * A i j = -A i j
    simp [hz]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08311.main := by
  intro n E i j S he _ hpossible
  constructor
  · obtain ⟨A,ha,fa⟩ := hpossible
    rintro ⟨B,hb,fb,hz⟩
    obtain ⟨C,hc,fc,hs⟩ := flipSign ha fa hb fb i j hz
    rcases lt_or_gt_of_ne ((fa i j).mpr he) with neg | pos
    · exact ⟨⟨C,hc,fc,by linarith⟩, ⟨A,ha,fa,neg⟩⟩
    · exact ⟨⟨A,ha,fa,pos⟩, ⟨C,hc,fc,by linarith⟩⟩
  · rintro ⟨⟨A,ha,fa,ap⟩, ⟨B,hb,fb,bn⟩⟩
    refine ⟨(-B i j) • A + A i j • B, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro k
      rw [diffusion_combo]
      exact add_pos (mul_pos (neg_pos.mpr bn) (ha.1 k)) (mul_pos ap (hb.1 k))
    · intro k l hkl
      rw [diffusion_combo, ha.2 k l hkl, hb.2 k l hkl]
      ring
    · intro k l h
      have hA : A k l = 0 := not_ne_iff.mp fun hn => h ((fa k l).mp hn)
      have hB : B k l = 0 := not_ne_iff.mp fun hn => h ((fb k l).mp hn)
      change -B i j * A k l + A i j * B k l = 0
      simp [hA,hB]
    · change -B i j * A i j + A i j * B i j = 0
      ring
