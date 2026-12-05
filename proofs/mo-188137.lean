import OMAStatements.S_mo_188137

namespace OMA.S_mo_188137

private def clean (c : Code) : Code :=
  Nat.Partrec.Code.recOn c .zero .succ .left .right
    (fun _ _ a b => .pair a b) (fun _ _ a b => .comp a b)
    (fun _ _ a b => .prec a b) (fun _ _ => .zero)

private abbrev C2 := Code × Code
private abbrev C3 := Code × C2
private abbrev C4 := Code × C3
private abbrev C5 := Code × C4

private theorem proj3 : Primrec (fun x : C5 => x.2.2.2) :=
  Primrec.comp (Primrec.snd (α := Code) (β := C2))
    (Primrec.comp (Primrec.snd (α := Code) (β := C3))
      (Primrec.snd (α := Code) (β := C4)))

private theorem projA : Primrec (fun x : C5 => x.2.2.2.1) :=
  Primrec.comp (Primrec.fst (α := Code) (β := Code)) proj3

private theorem projB : Primrec (fun x : C5 => x.2.2.2.2) :=
  Primrec.comp (Primrec.snd (α := Code) (β := Code)) proj3

private theorem cleanPR : Primrec clean :=
  Nat.Partrec.Code.primrec_recOn (α := Code) (σ := Code) (c := id)
    (z := fun _ => Nat.Partrec.Code.zero) (s := fun _ => Nat.Partrec.Code.succ) (l := fun _ => Nat.Partrec.Code.left) (r := fun _ => Nat.Partrec.Code.right)
    (pr := fun _ _ _ a b => Nat.Partrec.Code.pair a b) (co := fun _ _ _ a b => Nat.Partrec.Code.comp a b)
    (pc := fun _ _ _ a b => Nat.Partrec.Code.prec a b) (rf := fun _ _ _ => Nat.Partrec.Code.zero)
    Primrec.id (Primrec.const Nat.Partrec.Code.zero) (Primrec.const Nat.Partrec.Code.succ) (Primrec.const Nat.Partrec.Code.left) (Primrec.const Nat.Partrec.Code.right)
    (Primrec₂.comp Nat.Partrec.Code.primrec₂_pair projA projB)
    (Primrec₂.comp Nat.Partrec.Code.primrec₂_comp projA projB)
    (Primrec₂.comp Nat.Partrec.Code.primrec₂_prec projA projB) (Primrec.const Nat.Partrec.Code.zero)

private theorem evalClean (c : Code) (x : ℕ) :
    (clean c).eval x = Part.some (value c x) := by
  induction c generalizing x with
  | zero | succ | left | right | rfind' => rfl
  | pair f g hf hg =>
    change Nat.Partrec.Code.eval (.pair (clean f) (clean g)) x = _
    simp [Nat.Partrec.Code.eval, hf, hg, Seq.seq, value]
  | comp f g hf hg =>
    change ((clean g).eval x).bind (clean f).eval = _
    rw [hg x]
    exact (Part.bind_some (value g x) ((clean f).eval)).trans (hf _)
  | prec f g hf hg =>
    obtain ⟨a,k,rfl⟩ : ∃ a k, x = Nat.pair a k :=
      ⟨_, _, (Nat.pair_unpair x).symm⟩
    change Nat.Partrec.Code.eval (.prec (clean f) (clean g)) (Nat.pair a k) = _
    induction k with
    | zero => simpa [value] using hf a
    | succ k ih =>
      rw [Nat.Partrec.Code.eval_prec_succ, ih]
      let r := value (.prec f g) (Nat.pair a k)
      have t := (Part.bind_some r (fun i => (clean g).eval (Nat.pair a (Nat.pair k i)))).trans
        (hg (Nat.pair a (Nat.pair k r)))
      simpa only [r, value, Nat.unpair_pair, Part.bind_eq_bind, Nat.rec] using t

private theorem evalComputable : Computable₂ atIndex := by
  apply (Nat.Partrec.Code.eval_part.comp
    (cleanPR.to_comp.comp ((Computable.ofNat Code).comp Computable.fst)) Computable.snd).of_eq_tot
  intro x
  rw [evalClean]
  exact Part.mem_some_iff.mpr rfl

private def cap (n k : ℕ) : ℕ :=
  Nat.rec (atIndex 0 n) (fun j m => max m (atIndex (j+1) n)) k

private def threshold (n : ℕ) := cap n n

private theorem capBound (n k j : ℕ) (h : j ≤ k) : atIndex j n ≤ cap n k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    change atIndex j n ≤ max (cap n k) (atIndex (k+1) n)
    by_cases e : j = k+1
    · subst j; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private theorem thresholdComputable : Computable threshold := by
  have h : Computable₂ cap := by
    apply Computable.nat_rec (h := fun (x : ℕ × ℕ) (y : ℕ × ℕ) => max y.2 (atIndex (y.1+1) x.1)) Computable.snd (evalComputable.comp (Computable.const 0) Computable.fst)
    exact (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (evalComputable.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
        (Computable.fst.comp Computable.fst))).to₂
  exact h.comp Computable.id Computable.id

private def scan (i k : ℕ) : Bool :=
  Nat.rec false (fun j b => if threshold j < atIndex i j then true else b) k

private theorem scanComputable : Computable₂ scan := by
  apply Computable.nat_rec (h := fun (x : ℕ × ℕ) (y : ℕ × Bool) => if threshold y.1 < atIndex x.1 y.1 then true else y.2) Computable.snd (Computable.const false)
  have hi : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.1.1) :=
    Computable.fst.comp Computable.fst
  have hj : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.2.1) :=
    Computable.fst.comp Computable.snd
  have hb : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.2.2) :=
    Computable.snd.comp Computable.snd
  have ht := Primrec.nat_lt.decide.to_comp.comp (thresholdComputable.comp hj)
    (evalComputable.comp hi hj)
  apply Computable.of_eq (Computable.cond ht (Computable.const true) hb)
  intro x
  by_cases h : threshold x.2.1 < atIndex x.1.1 x.2.1 <;> simp [h]

private theorem scanSpec (i k : ℕ) :
    scan i k = true ↔ ∃ j < k, threshold j < atIndex i j := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    change (if threshold k < atIndex i k then true else scan i k) = true ↔ _
    by_cases h : threshold k < atIndex i k
    · simp only [if_pos h, true_iff]
      exact ⟨k, by omega, h⟩
    · rw [if_neg h, ih]
      constructor
      · rintro ⟨j,hj,hv⟩; exact ⟨j, by omega, hv⟩
      · rintro ⟨j,hj,hv⟩
        have ne : j ≠ k := fun e => h (e ▸ hv)
        exact ⟨j, by omega, hv⟩

end OMA.S_mo_188137

open OMA.S_mo_188137 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188137.main) := by
  intro conjecture
  let P := fun f : ℕ → ℕ => ∃ j, threshold j < f j
  have hIndex : indexDecidable P := by
    refine ⟨fun i => scan i i, scanComputable.comp Computable.id Computable.id, ?_⟩
    intro i
    rw [scanSpec]
    constructor
    · rintro ⟨j, _, hj⟩; exact ⟨j,hj⟩
    · rintro ⟨j,hj⟩
      refine ⟨j, ?_, hj⟩
      by_contra! h
      exact (Nat.not_lt_of_le (capBound j j i h)) hj
  obtain ⟨yes,no,_,_,oracle⟩ := conjecture P hIndex
  have hz : ¬ P (fun _ => 0) := by simp [P]
  obtain ⟨k,hk⟩ := (oracle (fun _ => 0) (Primrec.const 0)).2.mp hz
  let spike := fun j : ℕ => if j = k then threshold k + 1 else 0
  have hs : Primrec spike := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const k))
    (Primrec.const _) (Primrec.const 0)
  have hp : P spike := ⟨k, by simp [spike]⟩
  apply (oracle spike hs).2.mpr _ hp
  refine ⟨k, ?_⟩
  have same : (List.range k).map spike = (List.range k).map (fun _ => 0) := by
    apply List.map_congr_left
    intro j hj
    simp [spike, Nat.ne_of_lt (List.mem_range.mp hj)]
  rwa [same]
