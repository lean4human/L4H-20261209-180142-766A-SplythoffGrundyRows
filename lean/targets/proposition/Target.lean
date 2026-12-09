import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.SplitIfs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-- The two single moves, the equal double move, and the reflected split. -/
def SplythoffGrundyRows.move (p q : (ℕ × ℕ)) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 < p.2) ∨
  (∃ k, 1 ≤ k ∧ k ≤ min p.1 p.2 ∧ q = (p.1 - k, p.2 - k)) ∨
  (1 ≤ min p.1 p.2 ∧ q.1 + q.2 = max p.1 p.2 - min p.1 p.2)

/-- Every legal option has both coordinates at most the larger initial pile. -/
noncomputable def SplythoffGrundyRows.followers (p : (ℕ × ℕ)) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (max p.1 p.2 + 1)).product (Finset.range (max p.1 p.2 + 1)) |>.filter (SplythoffGrundyRows.move p)

private theorem SplythoffGrundyRows.moveDecreases (p q : (ℕ × ℕ))
    (h : SplythoffGrundyRows.move p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with h | h | h | h
  · omega
  · omega
  · rcases h with ⟨k, hk, hkm, rfl⟩
    omega
  · omega

private def SplythoffGrundyRows.missingNonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  omega

/-- The least natural number absent from a finite set. -/
def SplythoffGrundyRows.mex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (SplythoffGrundyRows.missingNonempty s)

/-- The Sprague–Grundy value of the position with ordered pile sizes `x` and `y`. -/
noncomputable def SplythoffGrundyRows.grundy (x y : ℕ) : ℕ := by
  classical
  exact SplythoffGrundyRows.mex (((SplythoffGrundyRows.followers (x, y)).attach.toList.map
    (fun q => SplythoffGrundyRows.grundy q.val.1 q.val.2)).toFinset)
termination_by x + y
decreasing_by
  classical
  exact SplythoffGrundyRows.moveDecreases (x, y) q.val ((Finset.mem_filter.mp q.property).2)

/-- Every row and every column contains each Sprague–Grundy value exactly once. -/
def wishpool_target_prop : Prop :=
  (∀ x g : ℕ, ∃! y, SplythoffGrundyRows.grundy x y = g) ∧
  (∀ y g : ℕ, ∃! x, SplythoffGrundyRows.grundy x y = g)
