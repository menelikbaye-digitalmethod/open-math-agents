import OMAStatements.S_mo_443008

namespace OMA.X_mo_443008

open OMA.S_mo_443008

variable {S T V W Z : Type} {ar : S → ℕ} {br : T → ℕ}

theorem sub_sub (u : V → Form ar W) (v : W → Form ar Z) (t : Form ar V) :
    (t.sub u).sub v = t.sub (fun x => (u x).sub v) := by
  induction t with
  | atom => rfl
  | conj a b ha hb | disj a b ha hb | impl a b ha hb => simp [Form.sub, ha, hb]
  | app s a ih => simp [Form.sub, ih]

theorem interp_sub (op : ∀ s, Form br (Fin (ar s)))
    (v : V → Form ar W) (t : Form ar V) :
    (t.sub v).interp op = (t.interp op).sub (fun x => (v x).interp op) := by
  induction t with
  | atom => rfl
  | conj a b ha hb | disj a b ha hb | impl a b ha hb => simp [Form.sub, Form.interp, ha, hb]
  | app s a ih => simp [Form.sub, Form.interp, sub_sub, ih]

theorem seq_map_twice {A B C : Type} (f : A → B) (g : B → C) (q : Seq A) :
    (q.map f).map g = q.map (g ∘ f) := by
  cases q
  simp [Seq.map, List.map_map]

theorem rule_map_twice {A B C : Type} (f : A → B) (g : B → C) (r : Rule A) :
    (r.map f).map g = r.map (g ∘ f) := by
  cases r
  simp [Rule.map, List.map_map, Function.comp_def, seq_map_twice]

theorem seq_id {A : Type} (q : Seq A) : q.map id = q := by cases q; simp [Seq.map]
theorem rule_id {A : Type} (r : Rule A) : r.map id = r := by
  cases r
  simp [Rule.map, show (Seq.map (id : A → A)) = id from funext seq_id]

theorem seq_instance (op : ∀ s, Form br (Fin (ar s))) (v : ℕ → Form ar ℕ)
    (q : Seq (Form ar ℕ)) : (q.map (Form.sub v)).map (Form.interp op) =
      (q.map (Form.interp op)).map (Form.sub (fun x => (v x).interp op)) := by
  simp only [seq_map_twice, Function.comp_def, interp_sub]

def Admissible (R : Rules ar) (r : Rule (Form ar ℕ)) : Prop :=
  ∀ v : ℕ → Form ar ℕ, (∀ p ∈ r.premises, Prov R (p.map (Form.sub v))) →
    Prov R (r.result.map (Form.sub v))

theorem translate (op : ∀ s, Form br (Fin (ar s))) {R : Rules ar} {U : Rules br}
    (hr : ∀ r ∈ R, Admissible U (r.map (Form.interp op))) {q} (h : Prov R q) :
    Prov U (q.map (Form.interp op)) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | weaken h _ ih =>
    apply Prov.weaken _ ih
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (h hb)
  | cut _ _ h₁ h₂ => exact .cut h₁ h₂
  | conjI _ _ h₁ h₂ => exact .conjI h₁ h₂
  | conjL _ ih => exact .conjL ih
  | conjR _ ih => exact .conjR ih
  | disjL _ ih => exact .disjL ih
  | disjR _ ih => exact .disjR ih
  | disjE _ _ _ h₁ h₂ h₃ => exact .disjE h₁ h₂ h₃
  | implI _ ih => exact .implI ih
  | implE _ _ h₁ h₂ => exact .implE h₁ h₂
  | scheme r h v _ ih =>
    rw [seq_instance]
    apply hr r h (fun x => (v x).interp op)
    intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    rw [← seq_instance]
    exact ih z hz

theorem on_old (op : ∀ s, Form br (Fin (ar s))) (t : Form baseAr V) :
    (old ar t).interp op = old br t := by
  induction t with
  | atom => rfl
  | conj a b ha hb | disj a b ha hb | impl a b ha hb =>
    simp [old, Form.interp] at *
    exact ⟨ha,hb⟩
  | app s => cases s

theorem old_base (t : Form baseAr V) : old baseAr t = t := by
  induction t with
  | atom => rfl
  | conj a b ha hb | disj a b ha hb | impl a b ha hb =>
    simp [old, Form.interp] at *
    exact ⟨ha,hb⟩
  | app s => cases s

def lowerRule : Rule (Form (solo 2) ℕ) :=
  ⟨[], ⟨[.conj (.atom 0) (.atom 1)], .app () (fun i => .atom i.val)⟩⟩

def Rstar : Rules (solo 2) := {lowerRule}

def projection (br : T → ℕ) (i : Fin 2) (s : Unit) : Form br (Fin (solo 2 s)) := .atom i

theorem projRule (Tgt : Rules br) (i : Fin 2) :
    Admissible Tgt (lowerRule.map (Form.interp (projection br i))) := by
  intro v _
  change Prov Tgt ⟨[.conj (v 0) (v 1)], v i.val⟩
  fin_cases i
  · exact .conjL (b := v 1) (.hyp (List.mem_cons_self))
  · exact .conjR (a := v 0) (.hyp (List.mem_cons_self))

theorem project (i : Fin 2) {q} (h : Prov Rstar q) :
    Prov (∅ : Rules baseAr) (q.map (Form.interp (projection baseAr i))) := by
  apply translate _ _ h
  intro r hr
  obtain rfl : r = lowerRule := hr
  exact projRule _ i

theorem conservative_star : Conservative Rstar := by
  intro q h
  have hp := project 0 h
  rw [seq_map_twice, show (Form.interp (projection baseAr 0) ∘ old (solo 2)) = id from
    funext (fun t : Form baseAr ℕ => (on_old _ t).trans (old_base t)), seq_id] at hp
  exact hp

def dropStar (n : ℕ) : ∀ s, Form (solo n) (Fin (pairAr 2 n s))
  | false => .atom (0 : Fin 2)
  | true => .app () Form.atom

theorem drop_right (n : ℕ) (t : Form (solo n) V) :
    (includeRight 2 n t).interp (dropStar n) = t := by
  induction t with
  | atom => rfl
  | conj a b ha hb | disj a b ha hb | impl a b ha hb =>
    simp [includeRight, Form.interp] at *
    exact ⟨ha,hb⟩
  | app s a ih =>
    cases s
    change Form.app () (fun i => (includeRight 2 n (a i)).interp (dropStar n)) = _
    rw [show (fun i => (includeRight 2 n (a i)).interp (dropStar n)) = a from funext ih]

theorem hereditary_star : Hereditary Rstar := by
  refine ⟨conservative_star, ?_⟩
  intro n Tgt hc q h
  apply hc
  have hr : ∀ r ∈ joint Rstar Tgt, Admissible Tgt (r.map (Form.interp (dropStar n))) := by
    rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · obtain rfl : r = lowerRule := hr
      exact projRule Tgt 0
    · rw [rule_map_twice, show (Form.interp (dropStar n) ∘ includeRight 2 n) = id
          from funext (drop_right n), rule_id]
      exact Prov.scheme r hr
  have hp := translate (dropStar n) hr h
  simpa only [seq_map_twice, Function.comp_def, on_old] using hp

def truth (v : ℕ → Prop) : Form baseAr ℕ → Prop
  | .atom x => v x
  | .conj a b => truth v a ∧ truth v b
  | .disj a b => truth v a ∨ truth v b
  | .impl a b => truth v a → truth v b
  | .app s _ => nomatch s

theorem sound (v : ℕ → Prop) {q} (h : Prov (∅ : Rules baseAr) q) :
    (∀ a ∈ q.ctx, truth v a) → truth v q.rhs := by
  induction h with
  | hyp hm => exact fun h => h _ hm
  | weaken hs _ ih => exact fun h => ih (fun _ ha => h _ (hs ha))
  | cut _ _ ha hb => intro h; apply hb; simpa using And.intro (ha h) h
  | conjI _ _ ha hb => exact fun h => ⟨ha h, hb h⟩
  | conjL _ ha => exact fun h => (ha h).1
  | conjR _ ha => exact fun h => (ha h).2
  | disjL _ ha => exact fun h => Or.inl (ha h)
  | disjR _ ha => exact fun h => Or.inr (ha h)
  | disjE _ _ _ hh ha hb =>
    intro h
    rcases hh h with h₁ | h₂
    · apply ha; simpa using And.intro h₁ h
    · apply hb; simpa using And.intro h₂ h
  | implI _ ha => intro h h₁; apply ha; simpa using And.intro h₁ h
  | implE _ _ ha hb => exact fun h => (ha h) (hb h)
  | scheme _ hr => exact hr.elim

theorem not_definable : ¬ Definable Rstar := by
  rintro ⟨t,h₁,h₂⟩
  let p : Fin 2 → Form (solo 2) ℕ := fun i => .atom i.val
  let q : Fin 2 → Form baseAr ℕ := fun i => .atom i.val
  have hx := project 0 h₁
  have hy := project 1 h₂
  change Prov ∅ ⟨[.atom 0], ((old (solo 2) t).sub p).interp (projection baseAr 0)⟩ at hx
  change Prov ∅ ⟨[((old (solo 2) t).sub p).interp (projection baseAr 1)], .atom 1⟩ at hy
  have he (i : Fin 2) : ((old (solo 2) t).sub p).interp (projection baseAr i) = t.sub q := by
    rw [interp_sub, on_old, old_base]
    rfl
  rw [he] at hx hy
  change Prov ∅ ⟨[.atom 0], t.sub q⟩ at hx
  change Prov ∅ ⟨[t.sub q], .atom 1⟩ at hy
  let v : ℕ → Prop := fun i => i = 0
  have ht : truth v (t.sub q) := sound v hx (by simp [truth,v])
  have hf := sound v hy (by simpa using ht)
  exact Nat.one_ne_zero hf

end OMA.X_mo_443008

open OMA.X_mo_443008 in
theorem OMA.solution : type_of% @OMA.S_mo_443008.main := by
  exact ⟨2, Rstar, hereditary_star, not_definable⟩
