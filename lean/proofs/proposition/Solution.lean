-- trureturing-ref: 2882afff00aba75d4fbf75339d3ca237942c4588
import Mathlib
import Target
import D5.S0.Certificates.Games.SplythoffGrundyRows

/-!
trureturing proves `result : claim` in `D5.S0.Certificates.Games.SplythoffGrundyRows` at the pinned
commit: every row and every column of the Splythoff Sprague–Grundy table contains each value exactly
once. The upstream `splythoffMove`, `followers`, `grundy` and `CrimGrundyRefutation.mex` have the
same equations as the topic's `move`, `followers`, `grundy` and `mex`. Both Grundy functions are
defined by well-founded recursion on `x + y`. Each satisfies the one-step equation
`grundy x y = mex (image of grundy over the followers of (x, y))`, and the two functions agree by
strong induction on `x + y`, because every follower has a smaller coordinate sum.
-/

theorem SplyBridge.mex_eq (s : Finset ℕ) :
    SplythoffGrundyRows.mex s = D5.S0.Certificates.Games.CrimGrundyRefutation.mex s := rfl

theorem SplyBridge.followers_eq (p : ℕ × ℕ) :
    SplythoffGrundyRows.followers p = D5.S0.Certificates.Games.SplythoffGrundyRows.followers p := by
  first
  | rfl
  | (unfold SplythoffGrundyRows.followers D5.S0.Certificates.Games.SplythoffGrundyRows.followers
     congr!)

theorem SplyBridge.mem_lt {p q : ℕ × ℕ}
    (hq : q ∈ D5.S0.Certificates.Games.SplythoffGrundyRows.followers p) :
    q.1 + q.2 < p.1 + p.2 := by
  classical
  have h := (Finset.mem_filter.mp hq).2
  rcases h with h | h | h | h
  · omega
  · omega
  · rcases h with ⟨k, hk, hkm, rfl⟩
    omega
  · omega

theorem SplyBridge.topic_step (x y : ℕ) :
    SplythoffGrundyRows.grundy x y =
      SplythoffGrundyRows.mex ((SplythoffGrundyRows.followers (x, y)).image
        (fun q => SplythoffGrundyRows.grundy q.1 q.2)) := by
  classical
  rw [SplythoffGrundyRows.grundy]
  congr 1
  apply Finset.ext
  intro n
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_coe]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, by simp, rfl⟩

theorem SplyBridge.upstream_step (x y : ℕ) :
    D5.S0.Certificates.Games.SplythoffGrundyRows.grundy x y =
      D5.S0.Certificates.Games.CrimGrundyRefutation.mex
        ((D5.S0.Certificates.Games.SplythoffGrundyRows.followers (x, y)).image
          (fun q => D5.S0.Certificates.Games.SplythoffGrundyRows.grundy q.1 q.2)) := by
  classical
  rw [D5.S0.Certificates.Games.SplythoffGrundyRows.grundy]
  congr 1
  apply Finset.ext
  intro n
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_coe]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, by simp, rfl⟩

theorem SplyBridge.grundy_eq_aux (s : ℕ) :
    ∀ x y : ℕ, x + y = s →
      SplythoffGrundyRows.grundy x y = D5.S0.Certificates.Games.SplythoffGrundyRows.grundy x y := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x y hs
    rw [SplyBridge.topic_step, SplyBridge.upstream_step, SplyBridge.mex_eq, SplyBridge.followers_eq]
    congr 1
    apply Finset.image_congr
    intro q hq
    have hlt : q.1 + q.2 < x + y := SplyBridge.mem_lt hq
    exact ih (q.1 + q.2) (by omega) q.1 q.2 rfl

theorem SplyBridge.grundy_eq (x y : ℕ) :
    SplythoffGrundyRows.grundy x y = D5.S0.Certificates.Games.SplythoffGrundyRows.grundy x y :=
  SplyBridge.grundy_eq_aux (x + y) x y rfl

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨hrow, hcol⟩ := D5.S0.Certificates.Games.SplythoffGrundyRows.result
  refine ⟨fun x g => ?_, fun y g => ?_⟩
  · simp only [SplyBridge.grundy_eq]
    exact hrow x g
  · simp only [SplyBridge.grundy_eq]
    exact hcol y g
