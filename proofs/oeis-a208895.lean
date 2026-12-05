import OMAStatements.S_oeis_a208895

namespace A208895Sol

open Finset

def Q {R : Type*} [CommRing R] (x : Fin 4 → R) : R := ∑ i, x i ^ 2

def cnt (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] (c : R) : ℕ :=
  (univ.filter (fun x : Fin 4 → R => Q x = c)).card

noncomputable def N (n : ℕ) : ℕ := (OMA.S_oeis_a208895.sols n).card

theorem N_eq (n : ℕ) [NeZero n] : N n = cnt (ZMod n) 1 := by
  unfold N cnt OMA.S_oeis_a208895.sols
  refine Finset.card_nbij' (fun v k => (((v k).val : ℕ) : ZMod n))
    (fun x k => ⟨(x k).val, ZMod.val_lt (x k)⟩) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      OMA.S_oeis_a208895.good] at hv ⊢
    have : (((∑ i, (v i).val ^ 2 : ℕ)) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 hv
    unfold Q
    push_cast at this
    exact this
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      OMA.S_oeis_a208895.good] at hx ⊢
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    unfold Q at hx
    simpa [ZMod.natCast_zmod_val] using hx
  · intro v _
    funext k
    apply Fin.ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (v k).isLt]
  · intro x _
    funext k
    simp

section Quat
variable {R : Type*} [CommRing R]

def qmul (w v : Fin 4 → R) : Fin 4 → R :=
  ![w 0 * v 0 - w 1 * v 1 - w 2 * v 2 - w 3 * v 3,
    w 0 * v 1 + w 1 * v 0 + w 2 * v 3 - w 3 * v 2,
    w 0 * v 2 - w 1 * v 3 + w 2 * v 0 + w 3 * v 1,
    w 0 * v 3 + w 1 * v 2 - w 2 * v 1 + w 3 * v 0]

def qconj (w : Fin 4 → R) : Fin 4 → R := ![w 0, -w 1, -w 2, -w 3]

theorem Q_qmul (w v : Fin 4 → R) : Q (qmul w v) = Q w * Q v := by
  simp [Q, qmul, Fin.sum_univ_four]; ring

theorem Q_qconj (w : Fin 4 → R) : Q (qconj w) = Q w := by
  simp [Q, qconj, Fin.sum_univ_four]

theorem Q_smul (c : R) (v : Fin 4 → R) : Q (fun k => c * v k) = c ^ 2 * Q v := by
  simp [Q, Fin.sum_univ_four]; ring

theorem qconj_qmul (w v : Fin 4 → R) : qmul (qconj w) (qmul w v) = fun k => Q w * v k := by
  funext k; fin_cases k <;> simp [Q, qmul, qconj, Fin.sum_univ_four] <;> ring

theorem qmul_qconj (w v : Fin 4 → R) : qmul w (qmul (qconj w) v) = fun k => Q w * v k := by
  funext k; fin_cases k <;> simp [Q, qmul, qconj, Fin.sum_univ_four] <;> ring

theorem qmul_smul (w v : Fin 4 → R) (c : R) :
    qmul w (fun k => c * v k) = fun k => c * qmul w v k := by
  funext k; fin_cases k <;> simp [qmul] <;> ring

theorem cnt_unit [Fintype R] [DecidableEq R] (u : Rˣ) (w : Fin 4 → R) (hw : Q w = u) :
    cnt R u = cnt R 1 := by
  unfold cnt
  symm
  refine Finset.card_nbij' (fun v => qmul w v)
    (fun v k => (↑u⁻¹ : R) * qmul (qconj w) v k) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    rw [Q_qmul, hv, hw, mul_one]
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    rw [Q_smul, Q_qmul, Q_qconj, hw, hv]
    have h1 : (↑u⁻¹ : R) * u = 1 := Units.inv_mul u
    linear_combination (↑u⁻¹ * (u : R) + 1) * h1
  · intro v _
    dsimp only
    rw [qconj_qmul]
    funext k
    rw [hw, ← mul_assoc, Units.inv_mul, one_mul]
  · intro v _
    dsimp only
    rw [qmul_smul, qmul_qconj]
    funext k
    rw [hw, ← mul_assoc, Units.inv_mul, one_mul]

end Quat

theorem cnt_zmod_unit (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    cnt (ZMod n) u = cnt (ZMod n) 1 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (u : ZMod n).val
  apply cnt_unit u ![(a : ZMod n), b, c, d]
  have : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ZMod n) = u := by
    rw [h, ZMod.natCast_zmod_val]
  push_cast at this
  simp only [Q, Fin.sum_univ_four]
  simpa [add_assoc] using this

def U (n : ℕ) [NeZero n] : ℕ := (univ.filter (fun x : Fin 4 → ZMod n => IsUnit (Q x))).card

theorem cnt_mul_totient (n : ℕ) [NeZero n] : cnt (ZMod n) 1 * Nat.totient n = U n := by
  unfold U
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Q x)
    (t := univ.map ⟨((↑) : (ZMod n)ˣ → ZMod n), Units.val_injective⟩)]
  · rw [Finset.sum_map]
    have : ∀ u : (ZMod n)ˣ,
        (filter (fun x => Q x = (u : ZMod n)) (filter (fun x => IsUnit (Q x)) univ)).card
          = cnt (ZMod n) 1 := by
      intro u
      rw [← cnt_zmod_unit n u, cnt, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ u.isUnit, h⟩
    simp only [Function.Embedding.coeFn_mk, this, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, smul_eq_mul]
    ring
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    obtain ⟨u, hu⟩ := hx
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨u, hu⟩

section Fiber
variable {G M F : Type*} [AddGroup G] [Fintype G] [AddMonoid M] [Fintype M] [DecidableEq M]
  [FunLike F G M] [AddMonoidHomClass F G M]

theorem fiber_card (f : F) (hf : Function.Surjective f) (y : M) :
    Fintype.card M * (univ.filter (fun x => f x = y)).card = Fintype.card G := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have : ∀ z : M, (filter (fun x => f x = z) univ).card = (filter (fun x => f x = y) univ).card :=
    fun z => AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl (fun z _ => this z), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

theorem count_pullback (f : F) (hf : Function.Surjective f) (P : M → Prop) [DecidablePred P] :
    Fintype.card M * (univ.filter (fun x => P (f x))).card
      = (univ.filter P).card * Fintype.card G := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ.filter P)]
  · have : ∀ z ∈ univ.filter P,
        (filter (fun x => f x = z) (filter (fun x => P (f x)) univ)).card
          = (filter (fun x => f x = 0) univ).card := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.filter_filter, ← AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf 0)]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ hz.2, h⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, ← fiber_card f hf 0]
    ring
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hx

end Fiber

theorem isUnit_iff_cast_ne_zero (p k : ℕ) (hp : p.Prime) (a : ZMod (p ^ (k + 1))) :
    IsUnit a ↔ ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) a ≠ 0 := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime, map_natCast, Ne,
    ZMod.natCast_eq_zero_iff, Nat.coprime_pow_right_iff (Nat.succ_pos k), Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

theorem U_prime_pow (p k : ℕ) (hp : p.Prime) [NeZero p] [NeZero (p ^ (k + 1))] :
    U (p ^ (k + 1)) = p ^ (4 * k) * U p := by
  have : Fact p.Prime := ⟨hp⟩
  set π := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) with hπ
  set PP := RingHom.compLeft π (Fin 4) with hPP
  have hsurj : Function.Surjective PP := by
    intro y
    exact ⟨fun i => (ZMod.ringHom_surjective π (y i)).choose,
      funext fun i => (ZMod.ringHom_surjective π (y i)).choose_spec⟩
  have hc := count_pullback PP hsurj (fun y => Q y ≠ 0)
  have h1 : U (p ^ (k + 1)) = (univ.filter (fun x => Q (PP x) ≠ 0)).card := by
    unfold U
    congr 1
    apply Finset.filter_congr
    intro x _
    rw [isUnit_iff_cast_ne_zero p k hp]
    have : Q (PP x) = π (Q x) := by
      simp only [Q, map_sum, map_pow]; rfl
    rw [this]
  have h2 : U p = (univ.filter (fun y : Fin 4 → ZMod p => Q y ≠ 0)).card := by
    unfold U
    congr 1
    apply Finset.filter_congr
    intro x _
    exact isUnit_iff_ne_zero
  rw [h1, h2]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.succ_eq_add_one] at hc
  have hp4 : 0 < p ^ 4 := pow_pos hp.pos 4
  apply Nat.eq_of_mul_eq_mul_left hp4
  rw [hc]
  ring

theorem N_prime_pow (p k : ℕ) (hp : p.Prime) : N (p ^ (k + 1)) = p ^ (3 * k) * N p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := cnt_mul_totient (p ^ (k + 1))
  have h2 := cnt_mul_totient p
  rw [U_prime_pow p k hp, ← h2, Nat.totient_prime_pow_succ hp, Nat.totient_prime hp] at h1
  rw [N_eq, N_eq]
  have hpos : 0 < p ^ k * (p - 1) := Nat.mul_pos (pow_pos hp.pos k) (Nat.sub_pos_of_lt hp.one_lt)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1]
  ring

theorem cnt_prod (R S T : Type*) [CommRing R] [Fintype R] [DecidableEq R] [CommRing S]
    [Fintype S] [DecidableEq S] [CommRing T] [Fintype T] [DecidableEq T] (e : R ≃+* S × T) :
    cnt R 1 = cnt S 1 * cnt T 1 := by
  unfold cnt
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (fun i => (e (x i)).1, fun i => (e (x i)).2))
    (fun yz i => e.symm (yz.1 i, yz.2 i)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, Set.mem_prod]
      at hx ⊢
    have h : e (Q x) = 1 := by rw [hx, map_one]
    simp only [Q, map_sum, map_pow] at h
    constructor
    · have := congrArg Prod.fst h
      simpa [Q, Prod.fst_sum] using this
    · have := congrArg Prod.snd h
      simpa [Q, Prod.snd_sum] using this
  · intro yz hyz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, Set.mem_prod]
      at hyz ⊢
    apply e.injective
    rw [map_one]
    simp only [Q, map_sum, map_pow, RingEquiv.apply_symm_apply]
    simp only [Q] at hyz
    ext
    · simp [Prod.fst_sum, hyz.1]
    · simp [Prod.snd_sum, hyz.2]
  · intro x _
    funext i
    simp
  · intro yz _
    simp

theorem N_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    N (a * b) = N a * N b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [N_eq, N_eq, N_eq]
  exact cnt_prod _ _ _ (ZMod.chineseRemainder hab)

theorem N_one : N 1 = 1 := by
  rw [N_eq]
  decide

theorem N_two : N 2 = 8 := by
  rw [N_eq]
  decide

section Field
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem sum_lin_ne (a e : K) (ha : a ≠ 0) :
    (∑ b : K, if a * b + e = 1 then 1 else 0 : ℕ) = 1 := by
  have : ∀ b : K, (a * b + e = 1 ↔ b = a⁻¹ * (1 - e)) := by
    intro b
    rw [eq_inv_mul_iff_mul_eq₀ ha, eq_sub_iff_add_eq]
  simp_rw [this]
  simp

theorem sum_unit_count :
    (∑ c : K, ∑ d : K, if c * d = 1 then 1 else 0 : ℕ) = Fintype.card K - 1 := by
  have : ∀ c : K, (∑ d : K, if c * d = 1 then 1 else 0 : ℕ) = if c = 0 then 0 else 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · rw [if_neg hc]
      have := sum_lin_ne c 0 hc
      simpa using this
  simp_rw [this]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  rw [if_pos rfl, zero_add]
  rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx))]
  simp [Finset.card_erase_of_mem, Finset.card_univ]

theorem hyp_count :
    (univ.filter (fun w : K × K × K × K => w.1 * w.2.1 + w.2.2.1 * w.2.2.2 = 1)).card
      = (Fintype.card K - 1) * Fintype.card K ^ 2
          + Fintype.card K * (Fintype.card K - 1) := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have hg : ∀ a : K, (∑ b : K, ∑ c : K, ∑ d : K,
      if a * b + c * d = 1 then 1 else 0 : ℕ)
        = if a = 0 then Fintype.card K * (Fintype.card K - 1) else Fintype.card K ^ 2 := by
    intro a
    by_cases ha : a = 0
    · rw [if_pos ha]
      subst ha
      simp only [zero_mul, zero_add]
      rw [sum_unit_count]
      simp
    · rw [if_neg ha]
      rw [Finset.sum_comm]
      have : ∀ c : K, (∑ b : K, ∑ d : K, if a * b + c * d = 1 then 1 else 0 : ℕ)
          = Fintype.card K := by
        intro c
        rw [Finset.sum_comm]
        simp [sum_lin_ne a _ ha]
      rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_const, Finset.card_univ,
        smul_eq_mul, sq]
  simp_rw [hg]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  rw [if_pos rfl]
  rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx))]
  simp [Finset.card_erase_of_mem, Finset.card_univ]
  ring

end Field

theorem cnt_eq_hyp {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a b : K)
    (hab : a ^ 2 + b ^ 2 = -1) (h2 : (2 : K) ≠ 0) :
    cnt K 1 = (univ.filter (fun w : K × K × K × K => w.1 * w.2.1 + w.2.2.1 * w.2.2.2 = 1)).card := by
  have h2' : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  unfold cnt
  refine Finset.card_nbij'
    (fun x => (x 0 - (a * x 2 - b * x 3), x 0 + (a * x 2 - b * x 3),
      x 1 - (b * x 2 + a * x 3), x 1 + (b * x 2 + a * x 3)))
    (fun w => ![(w.1 + w.2.1) * 2⁻¹, (w.2.2.1 + w.2.2.2) * 2⁻¹,
      -(a * ((w.2.1 - w.1) * 2⁻¹) + b * ((w.2.2.2 - w.2.2.1) * 2⁻¹)),
      b * ((w.2.1 - w.1) * 2⁻¹) - a * ((w.2.2.2 - w.2.2.1) * 2⁻¹)]) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    simp only [Q, Fin.sum_univ_four] at hx
    linear_combination hx - (x 2 ^ 2 + x 3 ^ 2) * hab
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    simp only [Q, Fin.sum_univ_four]
    obtain ⟨u1, v1, u2, v2⟩ := w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hw ⊢
    linear_combination hw + (((v1 - u1) * 2⁻¹) ^ 2 + ((v2 - u2) * 2⁻¹) ^ 2) * hab
      + (u1 * v1 + u2 * v2) * (2 * 2⁻¹ + 1) * h2'
  · intro x _
    funext k
    fin_cases k
    · simp
      linear_combination x 0 * h2'
    · simp
      linear_combination x 1 * h2'
    · simp
      linear_combination (-(a * (a * x 2 - b * x 3) + b * (b * x 2 + a * x 3))) * h2'
        - x 2 * hab
    · simp
      linear_combination (b * (a * x 2 - b * x 3) - a * (b * x 2 + a * x 3)) * h2'
        - x 3 * hab
  · intro w _
    obtain ⟨u1, v1, u2, v2⟩ := w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ext
    · simp only
      linear_combination u1 * h2' + ((v1 - u1) * 2⁻¹) * hab
    · simp only
      linear_combination v1 * h2' - ((v1 - u1) * 2⁻¹) * hab
    · simp only
      linear_combination u2 * h2' + ((v2 - u2) * 2⁻¹) * hab
    · simp only
      linear_combination v2 * h2' - ((v2 - u2) * 2⁻¹) * hab

theorem two_ne_zero_zmod (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')

theorem N_odd_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : (N p : ℤ) = (p : ℤ) ^ 3 - p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  rw [N_eq, cnt_eq_hyp a b hab (two_ne_zero_zmod p hp h2), hyp_count, ZMod.card]
  have h1 : 1 ≤ p := hp.one_lt.le
  push_cast [Nat.cast_sub h1]
  ring

noncomputable def J : ArithmeticFunction ℤ :=
  (↑(ArithmeticFunction.pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) *
    ArithmeticFunction.moebius

theorem J_mult : J.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_pow.natCast).mul
    ArithmeticFunction.isMultiplicative_moebius

theorem J_apply (m : ℕ) :
    J m = ∑ d ∈ m.divisors, (d : ℤ) ^ 2 * ArithmeticFunction.moebius (m / d) := by
  unfold J
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => (↑(ArithmeticFunction.pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) x *
      ArithmeticFunction.moebius y)]
  apply Finset.sum_congr rfl
  intro d _
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]

theorem J_prime_pow (p k : ℕ) (hp : p.Prime) :
    J (p ^ (k + 1)) = (p : ℤ) ^ (2 * k + 2) - (p : ℤ) ^ (2 * k) := by
  rw [J_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range k,
      ((p ^ i : ℕ) : ℤ) ^ 2 * ArithmeticFunction.moebius (p ^ (k + 1) / p ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
      if_neg (by omega)]
    simp
  rw [hz, Nat.pow_div (by omega) hp.pos, Nat.pow_div (by omega) hp.pos]
  simp only [Nat.sub_self, pow_zero, show k + 1 - k = 1 by omega, pow_one,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
  push_cast
  ring

theorem N_odd : ∀ m : ℕ, Odd m → (N m : ℤ) = m * J m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hodd
    have hpo : Odd p := (Nat.odd_pow_iff (by omega)).1 hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hpo
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [N_prime_pow p k hp, J_prime_pow p k hp]
    push_cast
    rw [N_odd_prime p hp hp2]
    ring
  | zero =>
    intro h
    exact absurd h (by decide)
  | one =>
    intro _
    rw [N_one, J_mult.map_one]
    simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    rcases Nat.odd_mul.1 hodd with ⟨hao, hbo⟩
    rw [N_mul a b (by omega) (by omega) hab, J_mult.map_mul_of_coprime hab]
    push_cast
    rw [iha hao, ihb hbo]
    ring

theorem N_two_pow (a : ℕ) : N (2 ^ a) = 2 ^ (3 * a) := by
  cases a with
  | zero => simpa using N_one
  | succ k =>
    rw [N_prime_pow 2 k Nat.prime_two, N_two]
    ring

theorem key (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * (Nat.divisors (2 * n)).sum
      (fun d => (d : ℤ) ^ 2 * ArithmeticFunction.moebius (2 * n / d)) = 3 * (N n : ℤ) := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  rw [← J_apply]
  have hm0 : 0 < m := hm.pos
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm.not_two_dvd_nat)
  have hcop2 : Nat.Coprime (2 ^ (a + 1)) m :=
    Nat.Coprime.pow_left (a + 1)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm.not_two_dvd_nat)
  rw [N_mul (2 ^ a) m (by positivity) hm0 hcop, N_two_pow]
  rw [show 2 * (2 ^ a * m) = 2 ^ (a + 1) * m by ring, J_mult.map_mul_of_coprime hcop2,
    J_prime_pow 2 a Nat.prime_two]
  push_cast
  rw [N_odd m hm]
  ring

end A208895Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a208895.main := by
  intro n hn
  unfold OMA.S_oeis_a208895.formula
  rw [A208895Sol.key n hn, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
  rfl
