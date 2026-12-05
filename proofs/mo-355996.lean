import OMAStatements.S_mo_355996
import Mathlib
open OMA.S_mo_355996
private def g : Graph := fun a b => a = b ∨ a.1 < b.1
private def path (b : ℕ → Bool) (i : ℕ) : V := (i,b i)
private def K := Set.range path
private lemma uniqueP (v : V) (n : ℕ) (hn : 0 < n) (x : Period g v n) (i : ℕ) : x.val i = v := by
  obtain ⟨h,h0,hp⟩ := x.property
  have mono : Monotone (fun j => (x.val j).1) := monotone_nat_of_le_succ fun j => by
    rcases h j with he|hlt
    · rw [he]
    · exact hlt.le
  have mult (k : ℕ) : x.val (k*n) = x.val 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,hp,ih]
  induction i with
  | zero => exact h0
  | succ i ih =>
    rcases h i with he|hlt
    · exact he.symm.trans ih
    · have hh := mono (show i+1 ≤ (i+1)*n by nlinarith)
      simp only [mult,h0,ih] at hh hlt
      omega
private def encode (n : ℕ) (b : Fin n → Bool) : Words K n :=
  ⟨fun i => (i.val,b i), path (fun j => if h : j < n then b ⟨j,h⟩ else false), ⟨_,rfl⟩,fun i => by simp [path,i.isLt]⟩
theorem OMA.solution : type_of% @OMA.S_mo_355996.main := by
  refine ⟨g,fun _ => Or.inl rfl,?_,?_⟩
  · intro v s hs
    refine ⟨1, fun n hn => ?_⟩
    have : Subsingleton (Period g v n) := ⟨fun x y => Subtype.ext (funext fun i => (uniqueP v n (by omega) x i).trans (uniqueP v n (by omega) y i).symm)⟩
    have hh := ENat.card_le_card_of_injective (show Function.Injective (fun _ : Period g v n => ()) from fun _ _ _ => Subsingleton.elim _ _)
    have hc : ENat.card (Period g v n) ≤ 1 := by simpa using hh
    exact (show (ENat.card (Period g v n)).toENNReal ≤ 1 by exact_mod_cast hc).trans (one_le_pow₀ hs.le)
  · intro ht
    obtain ⟨s,hs,hs'⟩ := exists_between (show (1:ENNReal) < 2 by norm_num)
    obtain ⟨N,hn⟩ := ht K (by rintro _ ⟨b,rfl⟩ i; exact Or.inr (Nat.lt_succ_self i)) (by
      have hc : Continuous path := continuous_pi fun i => continuous_const.prodMk (continuous_apply i)
      exact isCompact_range hc) s hs
    let n := N+1
    have hi : Function.Injective (encode n) := by
      intro a b hab
      exact funext fun i => congrArg (fun w : Words K n => (w.val i).2) hab
    have h := ENat.card_le_card_of_injective hi
    have hl : (2:ℕ∞)^n ≤ ENat.card (Words K n) := by simpa using h
    have hl' : (2:ENNReal)^n ≤ (ENat.card (Words K n)).toENNReal := by exact_mod_cast hl
    have hu := hn n (by dsimp [n]; omega)
    exact (not_lt_of_ge (hl'.trans hu)) (ENNReal.pow_lt_pow_left (Nat.succ_ne_zero N) hs')
