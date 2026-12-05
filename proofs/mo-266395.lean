import OMAStatements.S_mo_266395

open OMA.S_mo_266395

section Proof

private lemma neg_one_circle_pow_mod_two (n : ℕ) : (-1 : Circle) ^ n = (-1 : Circle) ^ (n % 2) := by
  have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [hn]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_one_circle_ne_one : (-1 : Circle) ≠ 1 := by
  intro h
  have hv := congrArg Subtype.val h
  simp at hv
  norm_num at hv

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_266395.main := by
  let G := Multiplicative (ZMod 4 × ZMod 2)
  let g : G := Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2))
  let c : G → G → Circle := fun x y =>
    (-1 : Circle) ^ (x.toAdd.1.val * y.toAdd.2.val)
  refine ⟨G, inferInstance, inferInstance, g, c, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro y
    exact mul_comm y g
  · intro x y z
    have hmul_add : ∀ u v : G, Multiplicative.toAdd (u * v) = Multiplicative.toAdd u + Multiplicative.toAdd v :=
      fun _ _ => rfl
    simp only [c, hmul_add, Prod.fst_add, Prod.snd_add]
    rw [neg_one_circle_pow_mod_two, neg_one_circle_pow_mod_two (x.toAdd.1.val * (y.toAdd.2 + z.toAdd.2).val),
      neg_one_circle_pow_mod_two ((x.toAdd.1 + y.toAdd.1).val * z.toAdd.2.val),
      neg_one_circle_pow_mod_two (x.toAdd.1.val * y.toAdd.2.val)]
    have hmul : ∀ m n : ℕ, (-1 : Circle) ^ m * (-1 : Circle) ^ n = (-1 : Circle) ^ ((m + n) % 2) := by
      intro m n
      rw [← pow_add, neg_one_circle_pow_mod_two]
    rw [hmul, hmul]
    congr 1
    have hmod4 : ∀ n : ℕ, (n % 4) % 2 = n % 2 := fun n => by omega
    have h1 : (y.toAdd.1.val * z.toAdd.2.val % 2 + x.toAdd.1.val * (y.toAdd.2 + z.toAdd.2).val % 2) % 2 =
        (y.toAdd.1.val * z.toAdd.2.val + x.toAdd.1.val * (y.toAdd.2.val + z.toAdd.2.val)) % 2 := by
      rw [ZMod.val_add]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have h2 : ((x.toAdd.1 + y.toAdd.1).val * z.toAdd.2.val % 2 + x.toAdd.1.val * y.toAdd.2.val % 2) % 2 =
        ((x.toAdd.1.val + y.toAdd.1.val) * z.toAdd.2.val + x.toAdd.1.val * y.toAdd.2.val) % 2 := by
      rw [ZMod.val_add]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hmod4]
    rw [h1, h2]
    ring_nf
  · intro x
    simp only [slant2, c, g, toAdd_ofAdd]
    have hx0 : (0 : ZMod 2).val = 0 := ZMod.val_zero
    have hg2 : (2 : ZMod 4).val = 2 := by decide
    rw [hx0, mul_zero, pow_zero, hg2]
    have hpow : (-1 : Circle) ^ (2 * x.toAdd.2.val) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow, div_one]
  · intro ω hω ⟨f, hf⟩
    let a : G := Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))
    let b : G := Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))
    have ha2 : a * a = g := by
      simp only [a, g]
      rfl
    have hab : a * b = b * a := mul_comm a b
    have hLHS : c a b * (f a * f b / f (a * b)) / (c b a * (f b * f a / f (b * a))) = (-1 : Circle) := by
      have hcab : c a b = (-1 : Circle) := by
        have h1 : (Multiplicative.toAdd a).1.val = 1 := by decide
        have h2 : (Multiplicative.toAdd b).2.val = 1 := by decide
        simp only [c, h1, h2, mul_one, pow_one]
      have hcba : c b a = 1 := by
        have h0 : (Multiplicative.toAdd b).1.val = 0 := by decide
        have h0' : (Multiplicative.toAdd a).2.val = 0 := by decide
        simp only [c, h0, h0', mul_zero, pow_zero]
      rw [hcab, hcba, one_mul, hab]
      have hdiv : (-1 : Circle) * (f b * f a / f (b * a)) / (f b * f a / f (b * a)) = (-1 : Circle) :=
        mul_div_cancel_right (-1 : Circle) (f b * f a / f (b * a))
      simpa [mul_comm (f a) (f b)] using hdiv
    have hRHS : slant3 g ω a b / slant3 g ω b a = 1 := by
      have e1 := hω a a a b
      have e2 := hω a a b a
      have e3 := hω a b a a
      have e4 := hω b a a a
      simp only [ha2, hab] at e1 e2 e3 e4
      have hprod : (ω g a b * ω a a (b * a)) * (ω a b a * ω a (b * a) a * ω a a b) *
            (ω (b * a) a a * ω a b g) * (ω a a a * ω b g a * ω b a a) =
          (ω a a b * ω a g b * ω a a a) * (ω g b a * ω a a (b * a)) *
            (ω b a a * ω a (b * a) a * ω a b a) * (ω (b * a) a a * ω b a g) := by
        rw [← e1, e2, ← e3, e4]
      have hcancel : ω g a b * ω a b g * ω b g a = ω a g b * ω g b a * ω b a g := by
        have h1 : (ω g a b * ω a b g * ω b g a) *
              (ω a a (b * a) * ω a b a * ω a (b * a) a * ω a a b * ω (b * a) a a * ω a a a * ω b a a) =
            (ω a g b * ω g b a * ω b a g) *
              (ω a a (b * a) * ω a b a * ω a (b * a) a * ω a a b * ω (b * a) a a * ω a a a * ω b a a) := by
          calc (ω g a b * ω a b g * ω b g a) *
                (ω a a (b * a) * ω a b a * ω a (b * a) a * ω a a b * ω (b * a) a a * ω a a a * ω b a a)
              = (ω g a b * ω a a (b * a)) * (ω a b a * ω a (b * a) a * ω a a b) *
                  (ω (b * a) a a * ω a b g) * (ω a a a * ω b g a * ω b a a) := by
                ac_rfl
            _ = (ω a a b * ω a g b * ω a a a) * (ω g b a * ω a a (b * a)) *
                  (ω b a a * ω a (b * a) a * ω a b a) * (ω (b * a) a a * ω b a g) := hprod
            _ = (ω a g b * ω g b a * ω b a g) *
                  (ω a a (b * a) * ω a b a * ω a (b * a) a * ω a a b * ω (b * a) a a * ω a a a * ω b a a) := by
                ac_rfl
        exact mul_right_cancel h1
      simp only [slant3]
      rw [div_div_div_eq, div_eq_one, hcancel]
      ac_rfl
    have hcomb : (-1 : Circle) = 1 := by
      rw [← hLHS, hf a b, hf b a, hRHS]
    exact neg_one_circle_ne_one hcomb
