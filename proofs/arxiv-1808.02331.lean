import OMAStatements.S_arxiv_1808_02331

open OMA.S_arxiv_1808_02331

private theorem grade_singleton (a : PUnit → ℕ) : grade a = a PUnit.unit := by
  simp [OMA.S_arxiv_1808_02331.grade]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1808_02331.main) := by
  intro h
  obtain ⟨B, hB⟩ := h PUnit 2 (by decide) (1 / 2) (by norm_num)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes B
  have hn : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hfac : (p ^ 2).primeFactorsList.length ≤ 2 := by
    simp [hp.primeFactorsList_pow]
  have hmin : (p ^ 2).minFac = p := hp.pow_minFac (by decide)
  have ha : grade (fun _ : PUnit => p ^ 2) = p ^ 2 := grade_singleton _
  have hc : IsComposite (fun _ : PUnit => p ^ 2) := by
    refine ⟨fun _ => p, fun _ => p, ?_, ?_, ?_⟩
    · simpa only [grade_singleton] using hp.two_le
    · simpa only [grade_singleton] using hp.two_le
    · intro x
      simp [pow_two]
  have heq (a : PUnit → ℕ) (h : grade a = p ^ 2) : a = fun _ => p ^ 2 := by
    funext x
    cases x
    rwa [grade_singleton] at h
  have htotal : Nat.card {a : PUnit → ℕ // grade a = p ^ 2} = 1 := by
    let : Unique {a : PUnit → ℕ // grade a = p ^ 2} :=
      ⟨⟨⟨_, ha⟩⟩, fun a => Subtype.ext (heq _ a.property)⟩
    exact Nat.card_unique
  have hcomp : Nat.card {a : PUnit → ℕ // grade a = p ^ 2 ∧ IsComposite a} = 1 := by
    let : Unique {a : PUnit → ℕ // grade a = p ^ 2 ∧ IsComposite a} :=
      ⟨⟨⟨_, ha, hc⟩⟩, fun a => Subtype.ext (heq _ a.property.1)⟩
    exact Nat.card_unique
  have hpB' : B ≤ (p ^ 2).minFac := by simpa only [hmin] using hpB
  have hbound := hB (p ^ 2) hn hfac hpB'
  norm_num [compositeRatio, htotal, hcomp] at hbound
