import OMAStatements.S_mo_203562

-- Problem: A digraph related to permutations (MathOverflow 203562)
-- Upstream: statements/mo-203562.lean (declaration OMA.S_mo_203562.main)
-- Credit: @marcusbuffett
-- Proof: P_4 is the line digraph of the overlapping-pattern graph on 3-patterns, so a Hamiltonian
-- path of P_4 is an Eulerian trail there. Rotating positions is a bijection of the vertices that
-- moves terminal patterns to initial patterns, so every 3-pattern occurs equally often as an
-- initial and as a terminal pattern; counting along the path then forces the terminal pattern of
-- the last vertex to equal the initial pattern of the first, which is an arrow back.

namespace OMA.P203562

open OMA.S_mo_203562

/-- Terminal length-3 pattern of a vertex. -/
def hcode (v : Equiv.Perm (Fin 4)) : Fin 3 → Fin 3 → Bool :=
  fun i j => decide (v i.succ < v j.succ)

/-- Initial length-3 pattern of a vertex. -/
def tcode (w : Equiv.Perm (Fin 4)) : Fin 3 → Fin 3 → Bool :=
  fun i j => decide (w i.castSucc < w j.castSucc)

theorem arrow_iff (v w : Equiv.Perm (Fin 4)) : Arrow v w ↔ hcode v = tcode w := by
  constructor
  · intro h
    funext i j
    simp only [hcode, tcode]
    exact decide_eq_decide.mpr (h i j)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [hcode, tcode] at this
    exact decide_eq_decide.mp this

/-- Rotating positions moves the terminal pattern to the front. -/
def rot (v : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) := (finRotate 4).trans v

theorem rot_castSucc (k : Fin 3) : finRotate 4 k.castSucc = k.succ :=
  Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last k)]; simp)

theorem tcode_rot (v : Equiv.Perm (Fin 4)) : tcode (rot v) = hcode v := by
  funext i j
  simp only [tcode, hcode, rot, Equiv.trans_apply, rot_castSucc]

theorem rot_injective : Function.Injective rot := by
  intro v w h
  apply Equiv.ext
  intro k
  have := congrArg (fun e : Equiv.Perm (Fin 4) => e ((finRotate 4).symm k)) h
  simpa [rot] using this

theorem count_chain {α β : Type} [DecidableEq β] (f g : α → β) (c : β) :
    ∀ (a : α) (l : List α), (a :: l).IsChain (fun x y => f x = g y) →
      ((a :: l).map f).count c + (if g a = c then 1 else 0) =
      ((a :: l).map g).count c +
        (if f ((a :: l).getLast (List.cons_ne_nil a l)) = c then 1 else 0)
  | a, [], _ => by
    by_cases h1 : f a = c <;> by_cases h2 : g a = c <;> simp [h1, h2]
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := count_chain f g c b l h.2
    rw [List.getLast_cons (List.cons_ne_nil b l)]
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at ih ⊢
    rw [h.1]
    split_ifs at ih ⊢ <;> omega

theorem mem_all {l : List (Equiv.Perm (Fin 4))} (hn : l.Nodup)
    (hl : l.length = Fintype.card (Equiv.Perm (Fin 4))) (x : Equiv.Perm (Fin 4)) : x ∈ l := by
  by_contra hx
  have h1 : l.toFinset ⊆ Finset.univ.erase x := by
    intro y hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    exact hx (List.mem_toFinset.mp hy)
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hn, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ] at h2
  have : 0 < Fintype.card (Equiv.Perm (Fin 4)) := Fintype.card_pos
  omega

theorem count_eq {l : List (Equiv.Perm (Fin 4))} (hn : l.Nodup)
    (hl : l.length = Fintype.card (Equiv.Perm (Fin 4))) (c : Fin 3 → Fin 3 → Bool) :
    (l.map hcode).count c = (l.map tcode).count c := by
  have hp : (l.map rot).Perm l := by
    rw [List.perm_ext_iff_of_nodup (hn.map rot_injective) hn]
    intro a
    constructor
    · intro _; exact mem_all hn hl a
    · intro _
      obtain ⟨b, hb⟩ : ∃ b, rot b = a := ⟨(finRotate 4).symm.trans a, by ext; simp [rot]⟩
      exact List.mem_map.mpr ⟨b, mem_all hn hl b, hb⟩
  have e : l.map hcode = (l.map rot).map tcode := by
    rw [List.map_map]
    congr 1
    funext v
    exact (tcode_rot v).symm
  rw [e]
  exact (hp.map tcode).count_eq c

end OMA.P203562

open OMA.P203562 OMA.S_mo_203562 in
theorem OMA.solution : type_of% @OMA.S_mo_203562.main := by
  intro p hn hl hh hc v hv
  cases p with
  | nil => simp at hh
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _), Option.mem_def,
      Option.some.injEq] at hv
    have hc' : (1 :: rest).IsChain (fun x y => hcode x = tcode y) :=
      hc.imp (fun x y h => (arrow_iff x y).1 h)
    have key := count_chain hcode tcode (hcode v) 1 rest hc'
    rw [count_eq hn hl, hv] at key
    rw [arrow_iff]
    by_contra hne
    have hne' : ¬ tcode 1 = hcode v := fun h => hne h.symm
    simp only [hne', if_false, if_true] at key
    omega
