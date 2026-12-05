import OMAStatements.S_oeis_a124197

/-!
A midpoint-closed finite set with at least two points is an arithmetic progression
of odd common difference. We use the argument of Noam D. Elkies in OEIS A124197.
-/

open Finset OMA.S_oeis_a124197

namespace A124197Proof

private def family (l u : ℕ) : Finset (Finset ℕ) :=
  (Icc l u).powerset.filter Good

private lemma mem_family {S : Finset ℕ} {l u : ℕ} :
    S ∈ family l u ↔ S ⊆ Icc l u ∧ Good S := by
  simp [family]

private lemma shift_good (S : Finset ℕ) : Good (S.image Nat.succ) ↔ Good S := by
  constructor
  · intro h x hx y hy hxy he
    have h' := h _ (mem_image_of_mem Nat.succ hx) _ (mem_image_of_mem Nat.succ hy)
      (Nat.succ_lt_succ hxy) (show Even (x.succ + y.succ) by
        rcases he with ⟨k,hk⟩
        exact ⟨k+1, by omega⟩)
    rcases mem_image.mp h' with ⟨z,hz,hz'⟩
    have : z = (x+y)/2 := by omega
    simpa [← this] using hz
  · intro h x hx y hy hxy he
    rcases mem_image.mp hx with ⟨u,hu,rfl⟩
    rcases mem_image.mp hy with ⟨v,hv,rfl⟩
    apply mem_image.mpr
    refine ⟨(u+v)/2, h _ hu _ hv (by omega) ?_, by omega⟩
    rcases he with ⟨k,hk⟩
    exact ⟨k-1, by omega⟩

private lemma shift_image (l u : ℕ) :
    (family l u).image (fun S => S.image Nat.succ) = family (l+1) (u+1) := by
  ext T
  constructor
  · intro ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hg⟩ := mem_family.mp hS
    refine mem_family.mpr ⟨?_, (shift_good S).mpr hg⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.succ_le_succ (mem_Icc.mp (hs hy)).1,
      Nat.succ_le_succ (mem_Icc.mp (hs hy)).2⟩
  · intro hT
    obtain ⟨ht,hg⟩ := mem_family.mp hT
    have back : (T.image Nat.pred).image Nat.succ = T := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        have hp := (mem_Icc.mp (ht hy)).1
        rwa [Nat.succ_pred_eq_of_pos (by omega : 0 < y)]
      · intro hx
        exact ⟨x.pred, ⟨x, hx, rfl⟩, Nat.succ_pred_eq_of_pos (by have := (mem_Icc.mp (ht hx)).1; omega)⟩
    refine mem_image.mpr ⟨T.image Nat.pred, mem_family.mpr ⟨?_, (shift_good _).mp (by rw [back]; exact hg)⟩, back⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (ht hy)
    rw [Nat.pred_eq_sub_one]
    exact mem_Icc.mpr ⟨by omega, by omega⟩

private lemma card_shift (l u : ℕ) : (family (l+1) (u+1)).card = (family l u).card := by
  rw [← shift_image, card_image_of_injective]
  exact Finset.image_injective Nat.succ_injective

private def endpoints (N : ℕ) : Finset (Finset ℕ) :=
  (family 1 (N+1)).filter (fun S => 1 ∈ S ∧ N+1 ∈ S)

private lemma second_difference (n : ℕ) :
    (a (n+2) : ℤ) - 2 * a (n+1) + a n = (endpoints (n+1)).card := by
  let A := family 1 (n+1)
  let B := family 2 (n+2)
  have hin : A ∩ B = family 2 (n+1) := by
    ext S
    simp only [A, B, mem_inter, mem_family]
    constructor
    · rintro ⟨⟨ha,hg⟩,hb,_⟩
      exact ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hb hx)).1,(mem_Icc.mp (ha hx)).2⟩,hg⟩
    · rintro ⟨h,hg⟩
      exact ⟨⟨fun x hx => mem_Icc.mpr ⟨by have := (mem_Icc.mp (h hx)).1; omega, (mem_Icc.mp (h hx)).2⟩,hg⟩,
        fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h hx)).1, by have := (mem_Icc.mp (h hx)).2; omega⟩,hg⟩
  have hu : (A ∪ B) ∪ endpoints (n+1) = family 1 (n+2) := by
    ext S
    simp only [A, B, endpoints, mem_union, mem_filter, mem_family]
    constructor
    · rintro ((⟨ha,hg⟩ | ⟨hb,hg⟩) | ⟨h,_⟩)
      · exact ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (ha hx)).1, by have := (mem_Icc.mp (ha hx)).2; omega⟩, hg⟩
      · exact ⟨fun x hx => mem_Icc.mpr ⟨by have := (mem_Icc.mp (hb hx)).1; omega, (mem_Icc.mp (hb hx)).2⟩, hg⟩
      · exact h
    · rintro ⟨h,hg⟩
      by_cases hl : 1 ∈ S
      · by_cases hr : n+2 ∈ S
        · exact Or.inr ⟨⟨h,hg⟩,hl,hr⟩
        · left; left
          exact ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h hx)).1, by
            have := (mem_Icc.mp (h hx)).2
            have : x ≠ n+2 := fun q => hr (q ▸ hx)
            omega⟩,hg⟩
      · left; right
        exact ⟨fun x hx => mem_Icc.mpr ⟨by
          have := (mem_Icc.mp (h hx)).1
          have : x ≠ 1 := fun q => hl (q ▸ hx)
          omega, (mem_Icc.mp (h hx)).2⟩,hg⟩
  have hdis : Disjoint (A ∪ B) (endpoints (n+1)) := by
    rw [Finset.disjoint_left]
    intro S hS hE
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hE
    rcases mem_union.mp hS with ha | hb
    · have := (mem_Icc.mp ((mem_family.mp ha).1 hr)).2
      omega
    · have := (mem_Icc.mp ((mem_family.mp hb).1 hl)).1
      omega
  have c₁ := Finset.card_union_add_card_inter A B
  rw [hin, card_shift 1 n] at c₁
  have c₂ := Finset.card_union_of_disjoint hdis
  rw [hu] at c₂
  change (family 1 (n+2)).card - 2 * ((family 1 (n+1)).card : ℤ) +
    (family 1 n).card = ((endpoints (n+1)).card : ℤ)
  change (A ∪ B).card + (family 1 n).card = (family 1 (n+1)).card + (family 2 (n+2)).card at c₁
  rw [card_shift 1 (n+1)] at c₁
  omega

private def progression (N d : ℕ) : Finset ℕ :=
  (Icc 1 (N+1)).filter (fun x => d ∣ x-1)

private lemma mem_progression {N d x : ℕ} :
    x ∈ progression N d ↔ (1 ≤ x ∧ x ≤ N+1) ∧ d ∣ x-1 := by
  simp [progression]

private lemma progression_good {N d : ℕ} (hd : Odd d) : Good (progression N d) := by
  intro x hx y hy hxy he
  obtain ⟨⟨hx₁,hx₂⟩,u,hu⟩ := mem_progression.mp hx
  obtain ⟨⟨hy₁,hy₂⟩,v,hv⟩ := mem_progression.mp hy
  have hsum : x+y = 2 + d*(u+v) := by
    rw [Nat.mul_add]
    omega
  rw [hsum] at he
  have hdne : ¬ Even d := Nat.not_even_iff_odd.mpr hd
  have huv : Even (u+v) := by simpa [Nat.even_add, Nat.even_mul, hdne] using he
  obtain ⟨t,ht⟩ := huv
  have hm : x+y = 2*(1+d*t) := by rw [hsum, ht]; ring
  exact mem_progression.mpr ⟨⟨by omega, by omega⟩, t, by omega⟩

/-- Between two successive members no midpoint can occur. The midpoint of
the first and third of three successive members must therefore be the second. -/
private lemma classify {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ∈ endpoints N) :
    ∃ d ∈ N.divisors.filter Odd, progression N d = S := by
  obtain ⟨hf, hone, hend⟩ := mem_filter.mp hS
  obtain ⟨hsub, hg⟩ := mem_family.mp hf
  have hcard : 2 ≤ S.card := by
    have hle : ({1,N+1} : Finset ℕ) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hle
    rwa [Finset.card_pair (by omega : 1 ≠ N+1)] at hc
  let e := S.orderEmbOfFin rfl
  let f (i : ℕ) := if h : i < S.card then e ⟨i,h⟩ else 0
  have f_eq (i : ℕ) (hi : i < S.card) : f i = e ⟨i,hi⟩ := dif_pos hi
  have fmem (i : ℕ) (hi : i < S.card) : f i ∈ S := by
    rw [f_eq i hi]
    exact S.orderEmbOfFin_mem _ _
  have covers {z : ℕ} (hz : z ∈ S) : ∃ i < S.card, f i = z := by
    have hz' : z ∈ Set.range e := by simpa [e] using hz
    obtain ⟨i,hi⟩ := hz'
    exact ⟨i, i.isLt, (f_eq i i.isLt).trans hi⟩
  have increasing {i j : ℕ} (hij : i < j) (hj : j < S.card) : f i < f j := by
    rw [f_eq i (by omega), f_eq j hj]
    exact e.strictMono (show (⟨i, by omega⟩ : Fin S.card) < ⟨j,hj⟩ from hij)
  have monotone {i j : ℕ} (hij : i ≤ j) (hj : j < S.card) : f i ≤ f j := by
    rcases hij.eq_or_lt with rfl | h
    · rfl
    · exact (increasing h hj).le
  have no_between (i : ℕ) (hi : i+1 < S.card) {z : ℕ} (hz : z ∈ S) :
      z ≤ f i ∨ f (i+1) ≤ z := by
    obtain ⟨j,hj,rfl⟩ := covers hz
    by_cases h : j ≤ i
    · exact Or.inl (monotone h (by omega))
    · exact Or.inr (monotone (by omega) hj)
  have opposite (i : ℕ) (hi : i+1 < S.card) : ¬ Even (f i + f (i+1)) := by
    intro he
    have hlt : f i < f (i+1) := increasing (Nat.lt_succ_self i) hi
    have hmid := hg _ (fmem i (by omega)) _ (fmem (i+1) hi) hlt he
    have hgap := no_between i hi hmid
    obtain ⟨t,ht⟩ := he
    omega
  have triple (i : ℕ) (hi : i+2 < S.card) :
      f i + f (i+2) = 2 * f (i+1) := by
    have hab := opposite i (by omega)
    have hbc := opposite (i+1) hi
    have he : Even (f i + f (i+2)) := by
      rw [Nat.even_add] at hab hbc ⊢
      tauto
    have hab' : f i < f (i+1) := increasing (Nat.lt_succ_self i) (by omega)
    have hbc' : f (i+1) < f (i+2) := increasing (Nat.lt_succ_self (i+1)) hi
    have hm := hg _ (fmem i (by omega)) _ (fmem (i+2) hi) (lt_trans hab' hbc') he
    have hl := no_between i (by omega) hm
    have hr := no_between (i+1) hi hm
    change (f i + f (i+2))/2 ≤ f (i+1) ∨ f (i+2) ≤ (f i + f (i+2))/2 at hr
    obtain ⟨t,ht⟩ := he
    omega
  have fzero : f 0 = 1 := by
    obtain ⟨i,hi,he⟩ := covers hone
    have hle := monotone (Nat.zero_le i) hi
    have hlo := (mem_Icc.mp (hsub (fmem 0 (by omega)))).1
    omega
  let d := f 1 - 1
  have hdpos : 0 < d := by
    have h := increasing (by decide : 0 < 1) (by omega : 1 < S.card)
    dsimp [d]; omega
  have hdodd : Odd d := by
    have h := opposite 0 (by omega)
    change ¬Even (f 0 + f 1) at h
    rw [Nat.even_iff, fzero] at h
    rw [Nat.odd_iff]
    dsimp [d]
    omega
  have formula (i : ℕ) : i < S.card → f i = 1+i*d := by
    induction i using Nat.twoStepInduction with
    | zero => simpa using fun _ : 0 < S.card => fzero
    | one => intro hi; simp only [one_mul]; dsimp [d]; omega
    | more i ih₁ ih₂ =>
      intro hi
      have h := triple i hi
      specialize ih₁ (by omega)
      specialize ih₂ (by omega)
      simp only [Nat.succ_mul] at ih₂ ⊢
      omega
  obtain ⟨j,hj,hend'⟩ := covers hend
  have hjval : N = j*d := by have := formula j hj; omega
  have hdvd : d ∣ N := ⟨j, by rw [hjval, Nat.mul_comm]⟩
  refine ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hdodd⟩, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨⟨hv₁,hv₂⟩,i,hi⟩ := mem_progression.mp hv
    have hiv : v = 1+i*d := by rw [Nat.mul_comm] at hi; omega
    have hij : i ≤ j := by
      apply Nat.le_of_mul_le_mul_right _ hdpos
      omega
    have hidx : i < S.card := lt_of_le_of_lt hij hj
    rw [hiv, ← formula i hidx]
    exact fmem i hidx
  · intro hv
    obtain ⟨i,hi,hiv⟩ := covers hv
    refine mem_progression.mpr ⟨mem_Icc.mp (hsub hv),i,?_⟩
    rw [← hiv, formula i hi, Nat.mul_comm]
    omega

private lemma endpoints_count {N : ℕ} (hN : 0 < N) :
    (endpoints N).card = a001227 N := by
  unfold a001227
  symm
  apply Finset.card_bij (fun d _ => progression N d)
  · intro d hd
    obtain ⟨hdv,hod⟩ := mem_filter.mp hd
    obtain ⟨hdvd,_⟩ := Nat.mem_divisors.mp hdv
    refine mem_filter.mpr ⟨mem_family.mpr ⟨fun x hx => mem_Icc.mpr (mem_progression.mp hx).1,
      progression_good hod⟩, mem_progression.mpr ⟨⟨by omega, by omega⟩,by simp⟩,
      mem_progression.mpr ⟨⟨by omega,by omega⟩, by simpa using hdvd⟩⟩
  · intro d hd e he same
    have incl {p q : ℕ} (hp : p ∈ N.divisors.filter Odd)
        (h : progression N p = progression N q) : q ∣ p := by
      have hb := Nat.le_of_dvd hN (Nat.mem_divisors.mp (mem_filter.mp hp).1).1
      have hm : p+1 ∈ progression N p := mem_progression.mpr ⟨⟨by omega,by omega⟩,by simp⟩
      rw [h] at hm
      simpa using (mem_progression.mp hm).2
    exact Nat.dvd_antisymm (incl he same.symm) (incl hd same)
  · intro S hS
    obtain ⟨d,hd,eq⟩ := classify hN hS
    exact ⟨d,hd,eq⟩

theorem result (n : ℕ) :
    (a (n+2) : ℤ) - 2 * a (n+1) + a n = a001227 (n+1) := by
  rw [second_difference, endpoints_count (Nat.succ_pos n)]

end A124197Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a124197.main := A124197Proof.result
