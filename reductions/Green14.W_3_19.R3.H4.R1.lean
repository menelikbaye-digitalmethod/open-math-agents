import OMAReductions.R_Green14_W_3_19_R3

-- Credit: @n1stal
/-!
# Reflection classes for the 349-site residue board 52286

Reflection in site 174 preserves the permitted residues and all progressions.
If either of sites 154 and 194 is red, orient the board with 154 red and
consider the color at 230. Otherwise orient the pair 134 and 214 in the same
way. These four physical boards are certified by the companion step proofs.
The parent board and its reflection lemma are due to @romius (PR 120887).
-/

namespace OMA.R_Green14_W_3_19_R3_H4_R1

private theorem impossible {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, w (a+t.val*d)=true) :
    ¬ (∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b) := by
  rintro ⟨col,a,d,hd,bound,mono⟩
  cases col with
  | true =>
    exact no3 a d hd bound ⟨by simpa using mono 0 (by decide),
      by simpa using mono 1 (by decide), by simpa using mono 2 (by decide)⟩
  | false =>
    obtain ⟨t,ht⟩ := hit19 a d hd bound
    exact Bool.noConfusion (ht.symm.trans (mono t (by change t.val ≤ 18; omega)))

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H3 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 134 = true → w 154 = false → w 194 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H4 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = false → w 194 = false → w 134 = false → w 214 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_19_R3.H4 := by
  intro h1 h2 h3 h4 w first last support no3 hit19
  let rev (x : ℕ) := w (348-x)
  have origin : rev 0 = true := by simpa [rev] using last
  have finish : rev 348 = true := by simpa [rev] using first
  have mask : ∀ i : Fin 349, (52286:ℕ).testBit ((348-i.val)%19) = (52286:ℕ).testBit (i.val%19) := by decide +kernel
  have suppRev : ∀ x : ℕ, 0<x → x<348 → rev x=true → (52286:ℕ).testBit (x%19)=true := by
    intro x hx hX hr
    rw [← mask ⟨x,by omega⟩]
    exact support (348-x) (by omega) (by omega) hr
  obtain ⟨nRev,hRev⟩ := OMA.R_Green14_W_3_19_R3.reverse_window (M:=348) no3 hit19
  have bad := impossible no3 hit19
  have badRev := impossible (w:=rev) nRev hRev
  cases a : w 154 with
  | true =>
    cases p : w 230 with
    | true => exact bad (h1 w first last support a p)
    | false => exact bad (h2 w first last support a p)
  | false =>
    cases z : w 194 with
    | true =>
      have flipA : rev 154 = true := z
      cases p : rev 230 with
      | true => exact badRev (h1 rev origin finish suppRev flipA p)
      | false => exact badRev (h2 rev origin finish suppRev flipA p)
    | false =>
      cases b : w 134 with
      | true => exact bad (h3 w first last support b a z)
      | false =>
        cases y : w 214 with
        | true => exact badRev (h3 rev origin finish suppRev y z a)
        | false => exact bad (h4 w first last support a z b y)

end OMA.R_Green14_W_3_19_R3_H4_R1
