import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2

/-! The odd part and the expansion identity are constructed together by strong induction. -/
private def expansion (m : ℕ) : ℕ :=
  m.factorization.prod fun p e => (1+p)^e

private lemma expansion_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expansion (a*b) = expansion a * expansion b := by
  unfold expansion
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)]

private lemma expanded (T : ℕ →* ℕ) (ht : T 2 = 2)
    (hs : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) (n : ℕ) (hn : 0 < n) :
    ∃ e m : ℕ, Odd m ∧ T n = 2^e*m ∧ n * expansion m = T n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨0, 1, odd_one, by simp, by simp [expansion]⟩
    by_cases h2 : n = 2
    · subst n
      exact ⟨1, 1, odd_one, by simp [ht], by simp [expansion, ht]⟩
    by_cases hp : n.Prime
    · have ho := hp.odd_of_ne_two h2
      obtain ⟨j, hj⟩ := ho
      let k := j+1
      have hk : 1+n = 2*k := by dsimp [k]; omega
      obtain ⟨e,m,hm,hT,hbal⟩ := ih k (by dsimp [k]; omega) (by dsimp [k]; omega)
      have hm0 : m ≠ 0 := by obtain ⟨u, hu⟩ := hm; omega
      have he : expansion n = 1+n := by
        simp [expansion, hp.factorization]
      have ht' : T n = n*(2*T k) := by
        rw [hs n hp (by omega), hk, map_mul, ht]
      refine ⟨e+1,n*m,(hp.odd_of_ne_two h2).mul hm, ?_, ?_⟩
      · rw [ht', hT, pow_succ]
        ring
      · rw [expansion_mul hn.ne' hm0, he, hk, ht', ← hbal]
        ring
    · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have hpos : 0 < a*b := hab ▸ hn
      have ha0 : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
      have hb0 : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
      obtain ⟨e,u,hu,htu,hbu⟩ := ih a ha ha0
      obtain ⟨f,v,hv,htv,hbv⟩ := ih b hb hb0
      have hu0 : u ≠ 0 := by obtain ⟨w, hw⟩ := hu; omega
      have hv0 : v ≠ 0 := by obtain ⟨w, hw⟩ := hv; omega
      refine ⟨e+f,u*v,hu.mul hv, ?_, ?_⟩
      · rw [← hab, map_mul, htu, htv, pow_add]
        ring
      · rw [← hab, map_mul, expansion_mul hu0 hv0, ← hbu, ← hbv]
        ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2.H1 := by
  intro T ht hs n hn
  obtain ⟨e,m,hm,hT,hbal⟩ := expanded T ht hs n hn
  have hm0 : m ≠ 0 := by obtain ⟨w, hw⟩ := hm; omega
  have hnd : ¬ 2 ∣ m := by obtain ⟨w, hw⟩ := hm; omega
  have hv : (T n).factorization 2 = e := by
    rw [hT, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  refine ⟨m,hm, ?_, ?_⟩
  · rw [hv]
    exact hbal.trans hT
  · intro r hr hr2
    rw [hT, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply]
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr2]
