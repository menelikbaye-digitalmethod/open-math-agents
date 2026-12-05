import OMAStatements.S_mo_503898

noncomputable section

open Monoid

private abbrev S3 : Type := Equiv.Perm (Fin 3)

private def u0 : S3 := Equiv.swap 0 1

private def v0 : S3 := Equiv.swap 1 2

private def w0 : S3 := v0 * u0 * v0⁻¹

private lemma u0_sq : u0 * u0 = 1 := by decide

private lemma v0_sq : v0 * v0 = 1 := by decide

private lemma u0_inv : u0⁻¹ = u0 := by decide

private lemma v0_inv : v0⁻¹ = v0 := by decide

private lemma w0_ne_one : w0 ≠ 1 := by decide

private lemma w0_ne_u0 : w0 ≠ u0 := by decide

private lemma v0_ne_one : v0 ≠ 1 := by decide

private lemma v0_ne_u0 : v0 ≠ u0 := by decide

private lemma u0_ne_one : u0 ≠ 1 := by decide

private def C0 : Subgroup (ℕ → S3) where
  carrier := { f | ∀ n, f n = 1 ∨ f n = u0 }
  mul_mem' {f g} hf hg n := by
    rcases hf n with hfn | hfn <;> rcases hg n with hgn | hgn
    · left; simp [hfn, hgn]
    · right; simp [hfn, hgn]
    · right; simp [hfn, hgn]
    · left; simp [hfn, hgn, u0_sq]
  one_mem' _ := Or.inl rfl
  inv_mem' {f} hf n := by
    rcases hf n with hfn | hfn
    · left; simp [hfn]
    · right; simp [hfn, u0_inv]

private def A0 : Subgroup (ℕ → S3) where
  carrier := { f | ∀ n, Odd n → (f n = 1 ∨ f n = u0) }
  mul_mem' {f g} hf hg n hn := by
    rcases hf n hn with hfn | hfn <;> rcases hg n hn with hgn | hgn
    · left; simp [hfn, hgn]
    · right; simp [hfn, hgn]
    · right; simp [hfn, hgn]
    · left; simp [hfn, hgn, u0_sq]
  one_mem' _ _ := Or.inl rfl
  inv_mem' {f} hf n hn := by
    rcases hf n hn with hfn | hfn
    · left; simp [hfn]
    · right; simp [hfn, u0_inv]

private def B0 : Subgroup (ℕ → S3) where
  carrier := { f | ∀ n, Even n → (f n = 1 ∨ f n = u0) }
  mul_mem' {f g} hf hg n hn := by
    rcases hf n hn with hfn | hfn <;> rcases hg n hn with hgn | hgn
    · left; simp [hfn, hgn]
    · right; simp [hfn, hgn]
    · right; simp [hfn, hgn]
    · left; simp [hfn, hgn, u0_sq]
  one_mem' _ _ := Or.inl rfl
  inv_mem' {f} hf n hn := by
    rcases hf n hn with hfn | hfn
    · left; simp [hfn]
    · right; simp [hfn, u0_inv]

private def fA0 : ↥C0 →* ↥A0 := Subgroup.inclusion (fun _ hf n _ => hf n)

private def fB0 : ↥C0 →* ↥B0 := Subgroup.inclusion (fun _ hf n _ => hf n)

private lemma fA0_inj : Function.Injective fA0 := Subgroup.inclusion_injective _

private lemma fB0_inj : Function.Injective fB0 := Subgroup.inclusion_injective _

private abbrev cexG (b : Bool) : Type := Bool.rec (↥A0) (↥B0) b

private instance cexG_group (b : Bool) : Group (cexG b) :=
  match b with
  | false => inferInstanceAs (Group ↥A0)
  | true => inferInstanceAs (Group ↥B0)

private instance cexG_decidableEq (b : Bool) : DecidableEq (cexG b) := Classical.decEq _

private def cexPhi (b : Bool) : ↥C0 →* cexG b :=
  match b with
  | false => fA0
  | true => fB0

private lemma cexPhi_inj (b : Bool) : Function.Injective (cexPhi b) := by
  cases b
  · exact fA0_inj
  · exact fB0_inj

private def bIdx (n : ℕ) : Bool := decide (Odd n)

private lemma bIdx_ne_succ (n : ℕ) : bIdx n ≠ bIdx (n + 1) := by
  dsimp [bIdx]
  cases Nat.even_or_odd n with
  | inl he =>
    have ho : Odd (n + 1) := he.add_odd odd_one
    have hne : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    simp [hne, ho]
  | inr ho =>
    have he : Even (n + 1) := ho.add_odd odd_one
    have hno : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr he
    simp [ho, hno]

private def uCoord (n : ℕ) : ↥C0 :=
  ⟨fun m => if m = n then u0 else 1, fun m => by by_cases hm : m = n <;> simp [hm]⟩

private def stepElAt (n : ℕ) : ∀ b : Bool, bIdx n = b → cexG b
  | false, h =>
    ⟨fun m => if m = n then v0 else 1, fun m hm => by
      have hn : Even n := by
        have : ¬ Odd n := by simpa [bIdx] using h
        exact Nat.not_odd_iff_even.mp this
      have hne : m ≠ n := fun heq => by subst heq; exact Nat.not_odd_iff_even.mpr hn hm
      simp [hne]⟩
  | true, h =>
    ⟨fun m => if m = n then v0 else 1, fun m hm => by
      have hn : Odd n := by simpa [bIdx] using h
      have hne : m ≠ n := fun heq => by subst heq; exact Nat.not_even_iff_odd.mpr hn hm
      simp [hne]⟩

private def stepEl (n : ℕ) : cexG (bIdx n) :=
  stepElAt n (bIdx n) rfl

private def evalCoord (m : ℕ) : ∀ b : Bool, cexG b → S3
  | false, x => x.1 m
  | true, x => x.1 m

private lemma evalCoord_mul (m : ℕ) (b : Bool) (x y : cexG b) :
    evalCoord m b (x * y) = evalCoord m b x * evalCoord m b y := by
  cases b <;> rfl

private lemma evalCoord_inv (m : ℕ) (b : Bool) (x : cexG b) :
    evalCoord m b x⁻¹ = (evalCoord m b x)⁻¹ := by
  cases b <;> rfl

private lemma evalCoord_cexPhi (m : ℕ) (b : Bool) (c : ↥C0) :
    evalCoord m b (cexPhi b c) = c.1 m := by
  cases b <;> rfl

private lemma evalCoord_stepElAt (n m : ℕ) (b : Bool) (hb : bIdx n = b) :
    evalCoord m b (stepElAt n b hb) = if m = n then v0 else 1 := by
  cases b <;> rfl

private lemma evalCoord_stepEl (n : ℕ) :
    evalCoord n (bIdx n) (stepEl n) = v0 := by
  simpa [stepEl] using evalCoord_stepElAt n n (bIdx n) rfl

private lemma stepElAt_comm_uCoord {i n : ℕ} (hne : i ≠ n) (b : Bool) (hb : bIdx n = b) :
    stepElAt n b hb * cexPhi b (uCoord i) * (stepElAt n b hb)⁻¹ = cexPhi b (uCoord i) := by
  cases b
  · apply Subtype.ext
    funext m
    change (stepElAt n false hb).1 m * (uCoord i).1 m * ((stepElAt n false hb).1 m)⁻¹ =
      (uCoord i).1 m
    dsimp [stepElAt, uCoord]
    by_cases hmn : m = n
    · simp [hmn, hne.symm]
    · simp [hmn]
  · apply Subtype.ext
    funext m
    change (stepElAt n true hb).1 m * (uCoord i).1 m * ((stepElAt n true hb).1 m)⁻¹ =
      (uCoord i).1 m
    dsimp [stepElAt, uCoord]
    by_cases hmn : m = n
    · simp [hmn, hne.symm]
    · simp [hmn]

private lemma stepEl_comm_uCoord {i n : ℕ} (hne : i ≠ n) :
    stepEl n * cexPhi (bIdx n) (uCoord i) * (stepEl n)⁻¹ = cexPhi (bIdx n) (uCoord i) :=
  stepElAt_comm_uCoord hne (bIdx n) rfl

private lemma stepEl_not_mem_range (n : ℕ) : stepEl n ∉ (cexPhi (bIdx n)).range := by
  rintro ⟨c, hc⟩
  have h1 := congr_arg (evalCoord n (bIdx n)) hc
  rw [evalCoord_cexPhi, evalCoord_stepEl] at h1
  rcases c.2 n with hc1 | hcu
  · exact v0_ne_one (h1.symm.trans hc1)
  · exact v0_ne_u0 (h1.symm.trans hcu)

private def stepMid (n : ℕ) : cexG (bIdx n) :=
  stepEl n * cexPhi (bIdx n) (uCoord n) * (stepEl n)⁻¹

private lemma stepMid_not_mem_range (n : ℕ) : stepMid n ∉ (cexPhi (bIdx n)).range := by
  rintro ⟨c, hc⟩
  have h1 := congr_arg (evalCoord n (bIdx n)) hc
  dsimp [stepMid] at h1
  rw [evalCoord_cexPhi, evalCoord_mul, evalCoord_mul, evalCoord_inv,
    evalCoord_stepEl, evalCoord_cexPhi] at h1
  have hu : (uCoord n).1 n = u0 := by simp [uCoord]
  rw [hu] at h1
  rcases c.2 n with hc1 | hcu
  · exact w0_ne_one (h1.symm.trans hc1)
  · exact w0_ne_u0 (h1.symm.trans hcu)

private def stepPush (n : ℕ) : PushoutI cexPhi :=
  PushoutI.of (bIdx n) (stepEl n)

private lemma stepPush_comm_uCoord {i n : ℕ} (hne : i ≠ n) :
    stepPush n * PushoutI.base cexPhi (uCoord i) * (stepPush n)⁻¹ =
      PushoutI.base cexPhi (uCoord i) := by
  dsimp [stepPush]
  rw [← PushoutI.of_apply_eq_base cexPhi (bIdx n) (uCoord i)]
  rw [← map_inv, ← map_mul, ← map_mul, stepEl_comm_uCoord hne]

private def gSeq : ℕ → PushoutI cexPhi
  | 0 => 1
  | n + 1 => gSeq n * stepPush n

private def xSeq (n : ℕ) : PushoutI cexPhi :=
  gSeq (n + 1) * PushoutI.base cexPhi (uCoord n) * (gSeq (n + 1))⁻¹

private lemma xSeq_eq_conj_of_le {i N : ℕ} (hi : i ≤ N) :
    xSeq i = gSeq (N + 1) * PushoutI.base cexPhi (uCoord i) * (gSeq (N + 1))⁻¹ := by
  induction N with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hiN : i ≤ N := Nat.lt_succ_iff.mp hlt
      rw [ih hiN]
      change gSeq (N + 1) * PushoutI.base cexPhi (uCoord i) * (gSeq (N + 1))⁻¹ =
        gSeq (N + 1) * stepPush (N + 1) * PushoutI.base cexPhi (uCoord i) *
          (gSeq (N + 1) * stepPush (N + 1))⁻¹
      calc gSeq (N + 1) * PushoutI.base cexPhi (uCoord i) * (gSeq (N + 1))⁻¹
          = gSeq (N + 1) * (stepPush (N + 1) * PushoutI.base cexPhi (uCoord i) *
              (stepPush (N + 1))⁻¹) * (gSeq (N + 1))⁻¹ := by
            rw [stepPush_comm_uCoord (show i ≠ N + 1 by omega)]
        _ = gSeq (N + 1) * stepPush (N + 1) * PushoutI.base cexPhi (uCoord i) *
              (gSeq (N + 1) * stepPush (N + 1))⁻¹ := by
            rw [mul_inv_rev]; group

private def CPrefix (N : ℕ) : Subgroup ↥C0 where
  carrier := { c | ∀ m, N < m → c.1 m = 1 }
  mul_mem' {a b} ha hb m hm := by simp [ha m hm, hb m hm]
  one_mem' _ _ := rfl
  inv_mem' {a} ha m hm := by simp [ha m hm]

private lemma cPrefix_finite (N : ℕ) : Finite ↥(CPrefix N) := by
  let f : ↥(CPrefix N) → (Fin (N + 1) → S3) := fun c k => c.1.1 k.1
  refine Finite.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  funext m
  by_cases hm : m ≤ N
  · exact congr_fun hab ⟨m, Nat.lt_succ_of_le hm⟩
  · have hgt : N < m := Nat.lt_of_not_ge hm
    exact (a.2 m hgt).trans (b.2 m hgt).symm

private def cexM : Subgroup (PushoutI cexPhi) := Subgroup.closure (Set.range xSeq)

private lemma cexM_mem_bounded {y : PushoutI cexPhi} (hy : y ∈ cexM) :
    ∃ N : ℕ, y ∈ Subgroup.closure (xSeq '' { i | i ≤ N }) := by
  refine Subgroup.closure_induction (k := Set.range xSeq)
    (p := fun y _ => ∃ N : ℕ, y ∈ Subgroup.closure (xSeq '' { i | i ≤ N })) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨n, rfl⟩
    exact ⟨n, Subgroup.subset_closure ⟨n, show n ≤ n from le_rfl, rfl⟩⟩
  · exact ⟨0, Subgroup.one_mem _⟩
  · rintro a b _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, Subgroup.mul_mem _ ?_ ?_⟩
    · refine (Subgroup.closure_le _).mpr ?_ hN₁
      rintro _ ⟨i, hi, rfl⟩
      exact Subgroup.subset_closure ⟨i, le_trans (show i ≤ N₁ from hi) (le_max_left _ _), rfl⟩
    · refine (Subgroup.closure_le _).mpr ?_ hN₂
      rintro _ ⟨i, hi, rfl⟩
      exact Subgroup.subset_closure ⟨i, le_trans (show i ≤ N₂ from hi) (le_max_right _ _), rfl⟩
  · rintro a _ ⟨N, hN⟩
    exact ⟨N, Subgroup.inv_mem _ hN⟩

private lemma cexM_locally_finite :
    ∀ S : Finset cexM, Finite (Subgroup.closure (S : Set cexM)) := by
  intro S
  classical
  have hmem : ∀ y ∈ S, ∃ N : ℕ, y.1 ∈ Subgroup.closure (xSeq '' { i | i ≤ N }) :=
    fun y _ => cexM_mem_bounded y.2
  choose N_of hN_of using hmem
  let N : ℕ := S.sup (fun y => if hy : y ∈ S then N_of y hy else 0)
  let φN : ↥C0 →* PushoutI cexPhi :=
    (MulAut.conj (gSeq (N + 1))).toMonoidHom.comp (PushoutI.base cexPhi)
  have hsub_conj : Subgroup.closure (xSeq '' { i | i ≤ N }) ≤ Subgroup.map φN (CPrefix N) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    have hiN : i ≤ N := hi
    refine ⟨uCoord i, fun m hm => ?_, ?_⟩
    · dsimp [uCoord]
      rw [if_neg (by omega)]
    · simp only [φN, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, MulAut.conj_apply]
      exact (xSeq_eq_conj_of_le hiN).symm
  have hS_sub : ∀ y ∈ S, y.1 ∈ Subgroup.map φN (CPrefix N) := by
    intro y hy
    have hle : N_of y hy ≤ N := by
      have := Finset.le_sup (f := fun z => if hz : z ∈ S then N_of z hz else 0) hy
      simpa [hy] using this
    have hy_cl : y.1 ∈ Subgroup.closure (xSeq '' { i | i ≤ N }) :=
      ((Subgroup.closure_le _).mpr (by
        rintro _ ⟨i, hi, rfl⟩
        exact Subgroup.subset_closure ⟨i, le_trans (show i ≤ N_of y hy from hi) hle, rfl⟩)) (hN_of y hy)
    exact hsub_conj hy_cl
  let ψ : ↥(Subgroup.closure (S : Set cexM)) → ↥(Subgroup.map φN (CPrefix N)) :=
    fun z => ⟨z.1.1, by
      have hz := z.2
      refine Subgroup.closure_induction (k := (S : Set cexM))
        (p := fun w _ => w.1 ∈ Subgroup.map φN (CPrefix N)) ?_ ?_ ?_ ?_ hz
      · intro y hy
        exact hS_sub y (Finset.mem_coe.mp hy)
      · exact Subgroup.one_mem _
      · intro a b _ _ ha hb
        exact Subgroup.mul_mem _ ha hb
      · intro a _ ha
        exact Subgroup.inv_mem _ ha⟩
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := congr_arg (fun z : ↥(Subgroup.map φN (CPrefix N)) => z.1) hab
    exact Subtype.ext (Subtype.ext h1)
  have : Finite ↥(CPrefix N) := cPrefix_finite N
  have : Finite ↥(Subgroup.map φN (CPrefix N)) := by
    let f : ↥(CPrefix N) → ↥(Subgroup.map φN (CPrefix N)) :=
      fun c => ⟨φN c.1, ⟨c.1, c.2, rfl⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, ⟨c, hc, rfl⟩⟩
      exact ⟨⟨c, hc⟩, rfl⟩
    exact Finite.of_surjective f hf
  exact Finite.of_injective ψ hψ_inj

section WordLength

private lemma coprodI_equivPair_tail_length {ι : Type*} {M : ι → Type*}
    [∀ i, Group (M i)] [DecidableEq ι] [∀ i, DecidableEq (M i)]
    (i : ι) (w : CoprodI.Word M) :
    (CoprodI.Word.equivPair i w).tail.toList.length ≤ w.toList.length := by
  have h := congr_arg (fun x : CoprodI.Word M => x.toList.length)
    ((CoprodI.Word.equivPair i).symm_apply_apply w)
  rw [CoprodI.Word.equivPair_symm] at h
  dsimp [CoprodI.Word.rcons] at h
  split_ifs at h with hd
  · rw [h]
  · simp [CoprodI.Word.cons] at h
    omega

private lemma coprodI_rcons_length_le {ι : Type*} {M : ι → Type*}
    [∀ i, Group (M i)] [∀ i, DecidableEq (M i)] (i : ι) (p : CoprodI.Word.Pair M i) :
    (CoprodI.Word.rcons p).toList.length ≤ p.tail.toList.length + 1 := by
  dsimp [CoprodI.Word.rcons]
  split_ifs
  · omega
  · simp [CoprodI.Word.cons]

private lemma normalWord_rcons_length_le {d : PushoutI.NormalWord.Transversal cexPhi}
    (b : Bool) (p : PushoutI.NormalWord.Pair d b) :
    (PushoutI.NormalWord.rcons b p).toList.length ≤ p.tail.toList.length + 1 := by
  have hr : (PushoutI.NormalWord.rcons b p).toWord =
      CoprodI.Word.rcons { p.toPair with head := (((d.compl b).equiv p.head).2 : cexG b) } := by
    dsimp [PushoutI.NormalWord.rcons]
    rw [CoprodI.Word.equivPair_symm]
  change (PushoutI.NormalWord.rcons b p).toWord.toList.length ≤ p.toPair.tail.toList.length + 1
  rw [hr]
  exact coprodI_rcons_length_le b _

private lemma normalWord_summand_smul_length_le {d : PushoutI.NormalWord.Transversal cexPhi}
    (b : Bool) (a : cexG b) (w : PushoutI.NormalWord d) :
    (PushoutI.of (φ := cexPhi) b a • w).toList.length ≤ w.toList.length + 1 := by
  classical
  rw [PushoutI.NormalWord.of_smul_eq_smul, PushoutI.NormalWord.summand_smul_def']
  have h1 := normalWord_rcons_length_le b
    { PushoutI.NormalWord.equivPair b w with
      head := a * (PushoutI.NormalWord.equivPair b w).head }
  have h2 : (PushoutI.NormalWord.equivPair b w).tail =
      (CoprodI.Word.equivPair b w.toWord).tail := by
    dsimp [PushoutI.NormalWord.equivPair]
    rw [CoprodI.Word.equivPair_tail_eq_inv_smul, CoprodI.Word.equivPair_tail_eq_inv_smul]
    simp only [CoprodI.Word.equivPair_smul_same, map_mul, mul_inv_rev, ← mul_smul,
      mul_assoc, inv_mul_cancel, mul_one]
  have h3 := coprodI_equivPair_tail_length b w.toWord
  rw [← h2] at h3
  change (PushoutI.NormalWord.rcons b _).toList.length ≤ _
  exact h1.trans (Nat.add_le_add_right h3 1)

private def wordLen (d : PushoutI.NormalWord.Transversal cexPhi) (g : PushoutI cexPhi) : ℕ :=
  (PushoutI.NormalWord.equiv (d := d) g).toList.length

private lemma normalWord_smul_length_le (d : PushoutI.NormalWord.Transversal cexPhi)
    (w w' : PushoutI.NormalWord d) :
    (w.prod • w').toList.length ≤ w.toList.length + w'.toList.length := by
  induction w using PushoutI.NormalWord.consRecOn with
  | empty =>
    simp
  | cons i g w hmw _ hgr _ ih =>
    rw [PushoutI.NormalWord.prod_cons, mul_smul]
    have hstep := normalWord_summand_smul_length_le i g (w.prod • w')
    have hcons : (PushoutI.NormalWord.cons g w hmw hgr).toList.length = w.toList.length + 1 := by
      simp [PushoutI.NormalWord.cons, CoprodI.Word.cons]
    rw [hcons]
    omega
  | base h w _ ih =>
    rw [PushoutI.NormalWord.prod_smul, mul_smul]
    have hl1 : (PushoutI.base cexPhi h • (w.prod • w')).toList.length = (w.prod • w').toList.length := by
      rw [PushoutI.NormalWord.base_smul_def]
    have hl2 : (PushoutI.base cexPhi h • w).toList.length = w.toList.length := by
      rw [PushoutI.NormalWord.base_smul_def]
    rw [hl1, hl2]
    exact ih

private lemma wordLen_mul_le (d : PushoutI.NormalWord.Transversal cexPhi)
    (u v : PushoutI cexPhi) : wordLen d (u * v) ≤ wordLen d u + wordLen d v := by
  dsimp [wordLen]
  have hu : u = (PushoutI.NormalWord.equiv (d := d) u).prod :=
    (PushoutI.NormalWord.equiv.symm_apply_apply u).symm
  have heq : PushoutI.NormalWord.equiv (d := d) (u * v) =
      (PushoutI.NormalWord.equiv (d := d) u).prod • PushoutI.NormalWord.equiv (d := d) v := by
    conv_lhs => rw [hu]
    dsimp [PushoutI.NormalWord.equiv]
    rw [mul_smul]
  rw [heq]
  exact normalWord_smul_length_le d _ _

private lemma wordLen_of_le_one (d : PushoutI.NormalWord.Transversal cexPhi)
    (b : Bool) (a : cexG b) : wordLen d (PushoutI.of b a) ≤ 1 := by
  dsimp [wordLen, PushoutI.NormalWord.equiv]
  have h := normalWord_summand_smul_length_le b a (PushoutI.NormalWord.empty (d := d))
  simpa using h

private def midTailList (n k : ℕ) : List (Σ b : Bool, cexG b) :=
  if h : k < n then
    ⟨bIdx k, stepEl k⟩ :: midTailList n (k + 1) ++ [⟨bIdx k, (stepEl k)⁻¹⟩]
  else
    [⟨bIdx n, stepMid n⟩]
termination_by n - k

private lemma midTailList_length (n k : ℕ) (hk : k ≤ n) :
    (midTailList n k).length = 2 * (n - k) + 1 := by
  by_cases h : k < n
  · rw [midTailList, dif_pos h, List.length_append, List.length_cons,
      List.length_singleton, midTailList_length n (k + 1) (by omega)]
    omega
  · rw [midTailList, dif_neg h, List.length_singleton]
    have heq : k = n := by omega
    subst heq
    simp
termination_by n - k

private lemma midTailList_ne_nil (n k : ℕ) : midTailList n k ≠ [] := by
  rw [midTailList]
  split_ifs <;> simp

private lemma midTailList_head (n k : ℕ) (_hk : k ≤ n) :
    ∃ x, (midTailList n k).head? = some x ∧ x.1 = bIdx k := by
  rw [midTailList]
  split_ifs with h
  · exact ⟨⟨bIdx k, stepEl k⟩, rfl, rfl⟩
  · have hkn : n = k := by omega
    subst hkn
    exact ⟨⟨bIdx n, stepMid n⟩, by simp, rfl⟩

private lemma midTailList_getLast (n k : ℕ) (hk : k ≤ n) :
    ∃ x, (midTailList n k).getLast? = some x ∧ x.1 = bIdx k := by
  by_cases h : k < n
  · rw [midTailList, dif_pos h]
    simp [List.getLast?_append, List.getLast?_cons]
  · rw [midTailList, dif_neg h]
    have hkn : n = k := by omega
    subst hkn
    exact ⟨⟨bIdx n, stepMid n⟩, rfl, rfl⟩

private lemma midTailList_chain (n k : ℕ) (_hk : k ≤ n) :
    (midTailList n k).IsChain (fun a b : Σ i : Bool, cexG i => a.1 ≠ b.1) := by
  by_cases h : k < n
  · rw [midTailList, dif_pos h]
    have ih := midTailList_chain n (k + 1) (by omega)
    obtain ⟨hd, hhd, hhd1⟩ := midTailList_head n (k + 1) (by omega)
    obtain ⟨gl, hgl, hgl1⟩ := midTailList_getLast n (k + 1) (by omega)
    have hcons : (⟨bIdx k, stepEl k⟩ :: midTailList n (k + 1)).IsChain
        (fun a b : Σ i : Bool, cexG i => a.1 ≠ b.1) := by
      rw [List.isChain_cons]
      refine ⟨fun b hb => ?_, ih⟩
      rw [hhd, Option.mem_some_iff] at hb
      subst hb
      rw [hhd1]
      exact bIdx_ne_succ k
    rw [List.cons_append] at *
    refine hcons.append (List.isChain_singleton _) fun a ha b hb => ?_
    have ha_last : (⟨bIdx k, stepEl k⟩ :: midTailList n (k + 1)).getLast? = some gl := by
      cases hm : midTailList n (k + 1) with
      | nil => exact absurd hm (midTailList_ne_nil n (k + 1))
      | cons x xs =>
        simp only [List.getLast?_cons_cons]
        rwa [hm] at hgl
    rw [ha_last, Option.mem_some_iff] at ha
    rw [List.head?_cons, Option.mem_some_iff] at hb
    subst ha hb
    rw [hgl1]
    exact (bIdx_ne_succ k).symm
  · rw [midTailList, dif_neg h]
    exact List.isChain_singleton _
termination_by n - k

private lemma midTailList_reduced (n k : ℕ) (_hk : k ≤ n) :
    ∀ x ∈ midTailList n k, x.2 ∉ (cexPhi x.1).range := by
  intro x hx
  by_cases h : k < n
  · rw [midTailList, dif_pos h, List.mem_append, List.mem_cons, List.mem_singleton] at hx
    rcases hx with (rfl | hx) | rfl
    · exact stepEl_not_mem_range k
    · exact midTailList_reduced n (k + 1) (by omega) x hx
    · dsimp
      rw [Subgroup.inv_mem_iff]
      exact stepEl_not_mem_range k
  · rw [midTailList, dif_neg h, List.mem_singleton] at hx
    subst hx
    exact stepMid_not_mem_range n
termination_by n - k

private lemma midTailList_ne_one (n k : ℕ) (hk : k ≤ n) :
    ∀ x ∈ midTailList n k, x.2 ≠ 1 := by
  intro x hx h1
  apply midTailList_reduced n k hk x hx
  rw [h1]
  exact Subgroup.one_mem _

private def xWord (n : ℕ) : CoprodI.Word cexG where
  toList := midTailList n 0
  ne_one := fun x hx => midTailList_ne_one n 0 (Nat.zero_le n) x hx
  chain_ne := midTailList_chain n 0 (Nat.zero_le n)

private lemma xWord_reduced (n : ℕ) : PushoutI.Reduced cexPhi (xWord n) :=
  midTailList_reduced n 0 (Nat.zero_le n)

private def listProd (l : List (Σ b : Bool, cexG b)) : PushoutI cexPhi :=
  (l.map fun x => PushoutI.of x.1 x.2).prod

private def tailProd (n k : ℕ) : PushoutI cexPhi :=
  if _h : k ≤ n then stepPush k * tailProd n (k + 1) else 1
termination_by n + 1 - k

private lemma listProd_midTailList (n k : ℕ) (hk : k ≤ n) :
    listProd (midTailList n k) =
      tailProd n k * PushoutI.base cexPhi (uCoord n) * (tailProd n k)⁻¹ := by
  by_cases h : k < n
  · rw [midTailList, dif_pos h]
    have hlt : k ≤ n := hk
    have ih := listProd_midTailList n (k + 1) (by omega)
    have htail : tailProd n k = stepPush k * tailProd n (k + 1) := by
      rw [tailProd, dif_pos hlt]
    dsimp [listProd] at ih ⊢
    rw [List.map_cons, List.map_append, List.map_singleton,
      List.prod_cons, List.prod_append, List.prod_singleton]
    rw [ih, htail]
    have hstep : PushoutI.of (bIdx k) (stepEl k) = stepPush k := rfl
    have hstep_inv : PushoutI.of (bIdx k) (stepEl k)⁻¹ = (stepPush k)⁻¹ := by
      dsimp [stepPush]; rw [map_inv]
    dsimp only
    rw [hstep, hstep_inv, mul_inv_rev]
    group
  · have hkn : k = n := by omega
    subst hkn
    rw [midTailList, dif_neg (lt_irrefl k)]
    have htail_succ : tailProd k (k + 1) = 1 := by
      rw [tailProd, dif_neg (by omega)]
    have htail : tailProd k k = stepPush k := by
      rw [tailProd, dif_pos le_rfl, htail_succ, mul_one]
    dsimp [listProd]
    rw [List.map_singleton, List.prod_singleton, htail]
    dsimp [stepMid, stepPush]
    rw [map_mul, map_mul, map_inv, PushoutI.of_apply_eq_base]
termination_by n - k

private lemma gSeq_mul_tailProd (n k : ℕ) (hk : k ≤ n + 1) :
    gSeq k * tailProd n k = gSeq (n + 1) := by
  by_cases h : k ≤ n
  · have ih := gSeq_mul_tailProd n (k + 1) (by omega)
    rw [tailProd, dif_pos h, ← mul_assoc]
    exact ih
  · have hkn : k = n + 1 := by omega
    subst hkn
    rw [tailProd, dif_neg (by omega), mul_one]
termination_by n + 1 - k

private lemma ofCoprodI_xWord_prod (n : ℕ) :
    PushoutI.ofCoprodI (xWord n).prod = xSeq n := by
  have h1 : PushoutI.ofCoprodI (xWord n).prod = listProd (midTailList n 0) := by
    dsimp [CoprodI.Word.prod, xWord, listProd]
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, PushoutI.ofCoprodI_of]
  rw [h1, listProd_midTailList n 0 (Nat.zero_le n)]
  have hg : tailProd n 0 = gSeq (n + 1) := by
    have := gSeq_mul_tailProd n 0 (Nat.zero_le _)
    simpa [gSeq] using this
  rw [hg]
  rfl

private lemma wordLen_xSeq (d : PushoutI.NormalWord.Transversal cexPhi) (n : ℕ) :
    wordLen d (xSeq n) = 2 * n + 1 := by
  obtain ⟨w', hw'prod, hw'map⟩ := (xWord_reduced n).exists_normalWord_prod_eq d
  rw [ofCoprodI_xWord_prod] at hw'prod
  have heq : PushoutI.NormalWord.equiv (d := d) (xSeq n) = w' := by
    rw [← hw'prod]
    exact (PushoutI.NormalWord.equiv (d := d)).apply_symm_apply w'
  dsimp [wordLen]
  rw [heq]
  have hlen := congr_arg List.length hw'map
  simp only [List.length_map] at hlen
  rw [hlen]
  dsimp [xWord]
  simpa using midTailList_length n 0 (Nat.zero_le n)

end WordLength

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503898.main) := by
  intro hmain
  let _ : ∀ b : Bool, Group (Bool.rec (↥A0) (↥B0) b) := fun b => match b with
    | false => inferInstanceAs (Group ↥A0)
    | true => inferInstanceAs (Group ↥B0)
  have hres := hmain (↥A0) (↥B0) (↥C0) fA0 fB0 fA0_inj fB0_inj cexM cexM_locally_finite
  change ∃ g : PushoutI cexPhi,
      cexM ≤ Subgroup.map (MulAut.conj g).toMonoidHom (PushoutI.of false).range ∨
      cexM ≤ Subgroup.map (MulAut.conj g).toMonoidHom (PushoutI.of true).range at hres
  obtain ⟨g, hconj⟩ := hres
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty cexPhi cexPhi_inj
  let n : ℕ := wordLen d g + wordLen d g⁻¹ + 1
  have hmem : xSeq n ∈ cexM := Subgroup.subset_closure ⟨n, rfl⟩
  have hlen_gt : wordLen d g + 1 + wordLen d g⁻¹ < wordLen d (xSeq n) := by
    rw [wordLen_xSeq]
    dsimp [n]
    omega
  have hconj_el : ∃ b : Bool, ∃ a : cexG b, xSeq n = g * PushoutI.of b a * g⁻¹ := by
    rcases hconj with hL | hR
    · obtain ⟨y, hy, hyx⟩ := hL hmem
      obtain ⟨a, rfl⟩ := hy
      exact ⟨false, a, hyx.symm⟩
    · obtain ⟨y, hy, hyx⟩ := hR hmem
      obtain ⟨a, rfl⟩ := hy
      exact ⟨true, a, hyx.symm⟩
  obtain ⟨b, a, hx_eq⟩ := hconj_el
  have hle1 : wordLen d (xSeq n) ≤ wordLen d (g * PushoutI.of b a) + wordLen d g⁻¹ := by
    rw [hx_eq]
    exact wordLen_mul_le d (g * PushoutI.of b a) g⁻¹
  have hle2 : wordLen d (g * PushoutI.of b a) ≤ wordLen d g + wordLen d (PushoutI.of b a) :=
    wordLen_mul_le d g (PushoutI.of b a)
  have hle3 : wordLen d (PushoutI.of b a) ≤ 1 := wordLen_of_le_one d b a
  omega

end
