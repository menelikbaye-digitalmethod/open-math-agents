import OMAReductions.R_Green14_W_3_18_R2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra

-- Credit: @wesleyfei1
-- The mask-intersection argument is adapted from the parent reduction.

namespace OMA.R_Green14_W_3_18_R2_H2_R1

private theorem runBit (m d a k : ℕ)
    (h : ∀ j ≤ k, m.testBit (a + j*d) = true) :
    ((List.range (k+1)).foldl (fun r j => r &&& (m >>> (j*d))) m).testBit a = true := by
  induction k with
  | zero => simpa using h 0 (by omega)
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.testBit_and, Nat.testBit_shiftRight]
    have hr := h (k+1) (by omega)
    have hl := ih (fun j hj => h j (by omega))
    simpa [hl, Nat.add_comm] using hr

private theorem window {m n : ℕ} (hmn : m ≤ n) (hpar : m % 2 = n % 2)
    (c : ℕ → Bool) (hpal : ∀ x < n, c (n-1-x) = c x)
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + ((if b then 18 else 3)-1)*d < n →
      ∃ t < (if b then 18 else 3), c (a+t*d)=b) :
    ∃ c : ℕ → Bool, (∀ x < m, c (m-1-x) = c x) ∧
      ∀ (b : Bool) (a d : ℕ), 0 < d → a + ((if b then 18 else 3)-1)*d < m →
        ∃ t < (if b then 18 else 3), c (a+t*d)=b := by
  let s := (n - m) / 2
  have hs : n = m + 2*s := by dsimp [s]; omega
  refine ⟨fun i => c (i+s), ?_, ?_⟩
  · intro x hx
    have he : m-1-x+s = n-1-(x+s) := by omega
    change c (m-1-x+s) = c (x+s)
    rw [he]
    exact hpal (x+s) (by omega)
  · intro b a d hd ha
    obtain ⟨t, ht, htval⟩ := havoid b (a+s) d hd (by omega)
    exact ⟨t, ht, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htval⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem witness_298 :
    ∃ c : ℕ → Bool, (∀ x < 298, c (298-1-x) = c x) ∧
      ∀ (b : Bool) (a d : ℕ), 0 < d → a + ((if b then 18 else 3)-1)*d < 298 →
        ∃ t < (if b then 18 else 3), c (a+t*d)=b := by
  let ones : ℕ := 0x90000814000308000241400120482001801000200600104812000a090000430000a0400024
  let zeros : ℕ := 0x36ffff7ebfffcf7fffdbebffedfb7dffe7fefffdff9ffefb7edfff5f6ffffbcffff5fbfffdb
  let c := ones.testBit
  have hpal : ∀ i : Fin 298, c (297 - i.val) = c i.val := by decide +kernel
  have hzeros : ∀ i : Fin 298, c i.val = false → zeros.testBit i.val = true := by decide +kernel
  have hrun0 : ∀ d : Fin 298, 0 < d.val →
      (List.range 18).foldl (fun r j => r &&& (zeros >>> (j*d.val))) zeros = 0 := by decide +kernel
  have hrun1 : ∀ d : Fin 298, 0 < d.val →
      (List.range 3).foldl (fun r j => r &&& (ones >>> (j*d.val))) ones = 0 := by decide +kernel
  refine ⟨c, fun x hx => hpal ⟨x,hx⟩, ?_⟩
  intro b a d hd hab
  have hshort : 1 ≤ (if b then 18 else 3)-1 := by cases b <;> decide
  have hd' : d < 298 := by
    have hh := Nat.mul_le_mul_right d hshort
    rw [Nat.one_mul] at hh
    omega
  by_contra! h
  cases b
  · change a + 2*d < 298 at hab
    have hc : ∀ j ≤ 2, ones.testBit (a+j*d) = true := by
      intro j hj
      specialize h j (by simpa using (show j < 3 by omega))
      exact Bool.eq_true_of_not_eq_false h
    have hbad := runBit ones d a 2 hc
    rw [hrun1 ⟨d,hd'⟩ hd] at hbad
    simp at hbad
  · change a + 17*d < 298 at hab
    have hc : ∀ j ≤ 17, zeros.testBit (a+j*d) = true := by
      intro j hj
      have gj := Nat.mul_le_mul_right d hj
      specialize h j (by simpa using (show j < 18 by omega))
      exact hzeros ⟨a+j*d, by omega⟩ (Bool.eq_false_of_not_eq_true h)
    have hbad := runBit zeros d a 17 hc
    rw [hrun0 ⟨d,hd'⟩ hd] at hbad
    simp at hbad


/-- After folding at the midpoint, with both middle sites false, the
central length-18 progression forces a true site among positions 141–148. -/
def H1 : Prop := ∀ q : Fin 150 → Bool,
  q 149 = false → (∃ i : Fin 8, q (Fin.ofNat 150 (141+i.val)) = true) →
  ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
    a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
    ∀ t : Fin (if b then 18 else 3),
      q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b

/-- With both middle sites true, the central length-3 progression
forces the adjacent site false. -/
def H2 : Prop := ∀ q : Fin 150 → Bool,
  q 149 = true → q 148 = false →
  ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
    a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
    ∀ t : Fin (if b then 18 else 3),
      q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b

theorem main : H1 → H2 → OMA.R_Green14_W_3_18_R2.H2 := by
  intro h1 h2
  have h300 : ¬ (∃ c : ℕ → Bool, (∀ x < 300, c (300-1-x) = c x) ∧
      ∀ (b : Bool) (a d : ℕ), 0 < d → a + ((if b then 18 else 3)-1)*d < 300 →
        ∃ t < (if b then 18 else 3), c (a+t*d)=b) := by
    rintro ⟨c, hpal, havoid⟩
    let q (i : Fin 150) : Bool := c i.val
    have folded (i : ℕ) (hi : i < 300) :
        q (Fin.ofNat 150 (min i (299-i))) = c i := by
      have hb : min i (299-i) < 150 := by omega
      change c ((min i (299-i)) % 150) = c i
      rw [Nat.mod_eq_of_lt hb]
      by_cases he : i ≤ 299-i
      · rw [min_eq_left he]
      · rw [min_eq_right (by omega)]
        exact hpal i hi
    have hcert : ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
        a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
        ∀ t : Fin (if b then 18 else 3),
          q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b := by
      cases hmid : q 149
      · apply h1 q hmid
        obtain ⟨t, ht, htval⟩ := havoid true 141 1 (by decide) (by decide)
        change t < 18 at ht
        simp only [Nat.mul_one] at htval
        have hjhi : min (141+t) (299-(141+t)) ≤ 149 := by omega
        have hjlo : 141 ≤ min (141+t) (299-(141+t)) := by omega
        have hq := (folded (141+t) (by omega)).trans htval
        have hjne : min (141+t) (299-(141+t)) ≠ 149 := by
          intro he
          rw [he] at hq
          change q 149 = true at hq
          simp [hmid] at hq
        let i : Fin 8 := ⟨min (141+t) (299-(141+t)) - 141, by omega⟩
        refine ⟨i, ?_⟩
        have he : 141+i.val = min (141+t) (299-(141+t)) := by dsimp [i]; omega
        rw [he]
        exact hq
      · apply h2 q hmid
        obtain ⟨t, ht, htval⟩ := havoid false 148 1 (by decide) (by decide)
        change t < 3 at ht
        simp only [Nat.mul_one] at htval
        have hq := (folded (148+t) (by omega)).trans htval
        have htzero : t = 0 := by
          by_contra hnt
          have he : min (148+t) (299-(148+t)) = 149 := by omega
          rw [he] at hq
          change q 149 = false at hq
          simp [hmid] at hq
        subst t
        exact hq
    obtain ⟨b, a, d, hd, hab, hfail⟩ := hcert
    obtain ⟨t, ht, htval⟩ := havoid b a.val d.val hd hab
    have ht' : t ≤ (if b then 18 else 3)-1 := by omega
    have hmul := Nat.mul_le_mul_right d.val ht'
    have hi : a.val+t*d.val < 300 := by omega
    exact hfail ⟨t, ht⟩ ((folded _ hi).trans htval)
  intro n hn
  constructor
  · rintro ⟨c, hpal, havoid⟩
    by_contra! hlarge
    exact h300 (window (m := 300) (by omega) (by omega) c hpal havoid)
  · intro hnle
    obtain ⟨c, hpal, havoid⟩ := witness_298
    exact window hnle (by omega) c hpal havoid

end OMA.R_Green14_W_3_18_R2_H2_R1
