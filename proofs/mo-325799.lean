import OMAStatements.S_mo_325799
import Mathlib
open OMA.S_mo_325799
private def val (v : ℕ → ℕ) : F → ℕ
| .top => 3 | .bot => 0 | .atom i => v i | .neg p => if val v p % 2 = 0 then 1 else 0
| .conj p q => (val v p % 2)*(val v q % 2) | .dia p => val v p / 2 % 2
private def T : Set F := {p | ∀ v, val v p % 2 = 1}
private theorem substV (v s p) : val v (sub s p) = val (fun i => val v (s i)) p := by induction p <;> simp_all [val,sub]
private theorem truth (v p) : propVal (fun i => v i % 2 = 1) (fun r => val v r / 2 % 2 = 1) p ↔ val v p % 2 = 1 := by
 induction p with
 | conj p q hp hq => simp only [propVal,hp,hq,val]; have := Nat.mod_lt (val v p) (by decide : 0 < 2); have := Nat.mod_lt (val v q) (by decide : 0 < 2); rcases (show val v p % 2 = 0 ∨ val v p % 2 = 1 by omega) with h|h <;> simp [h] <;> omega
 | neg p hp => simp only [propVal,hp,val]; split <;> simp_all <;> omega
 | _ => simp [propVal,val]

private def laws (l : List ℕ) (n m : ℕ) :=
 l.getD 0 0 = 3 ∧ l.getD 1 0 = 0 ∧
 l.getD (3+4*n) 0 = (1 / (1 + l.getD n 0 % 2)) ∧
 l.getD (4+4*Nat.pair n m) 0 = l.getD n 0 % 2 * (l.getD m 0 % 2) ∧
 l.getD (5+4*n) 0 = l.getD n 0 / 2 % 2
private def checkL (k : ℕ) (l : List ℕ) (n m : ℕ) :=
 l.getD 0 0 = 3 ∧ (1 ≤ k → l.getD 1 0 = 0) ∧
 (3+4*n ≤ k → l.getD (3+4*n) 0 = (1 / (1 + l.getD n 0 % 2))) ∧
 (4+4*Nat.pair n m ≤ k → l.getD (4+4*Nat.pair n m) 0 = l.getD n 0 % 2 * (l.getD m 0 % 2)) ∧
 (5+4*n ≤ k → l.getD (5+4*n) 0 = l.getD n 0 / 2 % 2)
private def P (k : ℕ) := ∀ l : List ℕ, ¬ ((∀ n m, checkL k l n m) ∧ ¬ l.getD k 0 % 2 = 1)
private theorem arP : Ar P := by
 unfold P; apply Ar.lists (p := fun z => ¬ ((∀ n m, checkL z.1 z.2 n m) ∧ ¬ z.2.getD z.1 0 % 2 = 1)); apply Ar.neg; apply Ar.and
 · apply Ar.all (p := fun z : (ℕ × List ℕ) × ℕ => ∀ m, checkL z.1.1 z.1.2 z.2 m); apply Ar.all (p := fun z : ((ℕ × List ℕ) × ℕ) × ℕ => checkL z.1.1.1 z.1.1.2 z.1.2 z.2); unfold checkL <;> repeat' first | apply Ar.and | apply Ar.imp | apply Ar.eqn | apply Ar.leq | exact TermPR.var | apply TermPR.fst | apply TermPR.snd | apply TermPR.const | apply TermPR.lookup | apply TermPR.bin Nat.add (by simp) | apply TermPR.bin Nat.mul (by simp) | apply TermPR.bin Nat.mod (by simp) | apply TermPR.bin Nat.div (by simp) | apply TermPR.bin Nat.pair (by simp)
 · apply Ar.neg; apply Ar.eqn <;> repeat' first | exact TermPR.var | apply TermPR.const | apply TermPR.fst | apply TermPR.snd | apply TermPR.lookup | apply TermPR.bin Nat.mod (by simp)
private theorem soundL {k l} (h : ∀ n m, checkL k l n m) (p : F) (hp : code p ≤ k) : l.getD (code p) 0 = val (fun i => l.getD (code (.atom i)) 0) p := by
 induction p with
 | top => exact (h 0 0).1
 | bot => exact (h 0 0).2.1 hp
 | atom => rfl
 | neg p ih => simp only [code]; rw [(h (code p) 0).2.2.1 hp, ih (by simp [code] at hp; omega)]; simp only [val]; split <;> rename_i he <;> simp_all [code,show ∀ a : ℕ, a % 2 ≠ 0 → a % 2 = 1 by omega]
 | dia p ih => simp only [code]; rw [(h (code p) 0).2.2.2.2 hp, ih (by simp [code] at hp; omega)]; rfl
 | conj p q ih jh => have a := Nat.left_le_pair (code p) (code q); have b := Nat.right_le_pair (code p) (code q); simp only [code]; rw [(h (code p) (code q)).2.2.2.1 hp, ih (by simp [code] at hp; omega), jh (by simp [code] at hp; omega)]; rfl
private def decF (n : ℕ) : F := if n = 0 then .top else if n = 1 then .bot else match n%4 with
 | 2 => .atom ((n-2)/4) | 3 => .neg (decF ((n-3)/4)) | 0 => .conj (decF (Nat.unpair ((n-4)/4)).1) (decF (Nat.unpair ((n-4)/4)).2) | _ => .dia (decF ((n-5)/4))
termination_by n
decreasing_by all_goals first | omega | (have := Nat.unpair_left_le ((n-4)/4); have := Nat.unpair_right_le ((n-4)/4); omega)
private theorem decode (p : F) : decF (code p) = p := by induction p <;> rw [decF] <;> simp_all [code,Nat.add_mul_mod_self_left,Nat.mul_comm] <;> omega
private theorem equivP (p : F) : p ∈ T ↔ P (code p) := by
 constructor
 · intro h l ⟨hl,hn⟩; exact hn (by rw [soundL hl p le_rfl]; apply h)
 · intro h v
   let f := fun n => val v (decF n)
   let l := List.ofFn (fun i : Fin (code p + 1) => f i.val)
   have e (n) (hn : n ≤ code p) : l.getD n 0 = f n := by
     have hl : n < l.length := by simpa only [l,List.length_ofFn] using Nat.lt_succ_of_le hn
     rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; simp only [Option.getD_some,l,List.getElem_ofFn]
   have hl : ∀ n m, checkL (code p) l n m := by
    intro n m
    have a := Nat.left_le_pair n m; have b := Nat.right_le_pair n m
    unfold checkL
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> repeat rw [e _ (by omega)]
    all_goals simp only [f]
    all_goals conv_lhs => rw [decF]
    all_goals simp [Nat.mul_comm,val] <;> split <;> first | omega | rfl | (simp [val]; split <;> rename_i he <;> simp_all [show ∀ a : ℕ, a % 2 ≠ 0 → a % 2 = 1 by omega])
   by_contra bad
   apply h l ⟨hl,?_⟩
   rw [e _ le_rfl]; simpa only [f, decode] using bad
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325799.main) := by
 intro H
 have ht : Like T := by
  refine ⟨fun h => by have := h (fun _ => 0); contradiction, fun p hp s v => by rw [substV]; apply hp, ?_⟩
  intro p h v; apply (truth v p).mp; apply h; intro q hq; exact (truth v q).mpr (hq v)
 obtain ⟨D,_,_,f,par,h⟩ := H T ⟨P,arP,equivP⟩ ht
 have a : F.dia .top ∈ T := by intro v; norm_num [val]
 have b := (h _).mp a
 have c : F.dia (.conj .top .top) ∈ T := (h _).mpr (by simpa [eval] using b)
 have := c (fun _ => 0); contradiction
