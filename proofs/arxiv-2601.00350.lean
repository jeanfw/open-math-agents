import OMAStatements.S_arxiv_2601_00350

/-!
Counterexample to the first conjunct, with `X = Bool`, constant budget `E t = 1` and detection
function `d x u = min u 1`. For each cell `b`, the plan putting the whole budget on `b` at all
times is admissible and detects `b` with value `1`. A plan `ψ` at least as good as all of these
needs `ψ b 0 ≥ 1` for both cells, so its cost at time `0` is at least `2`, not `1`.
-/
namespace Arxiv260100350
open OMA.S_arxiv_2601_00350
open scoped NNReal

/-- All the budget on the single cell `b`, at all times. -/
def spike (b : Bool) : Bool → ℝ≥0 → ℝ≥0 := fun x _ => if x = b then 1 else 0

theorem spike_adm (b : Bool) : admissible cellCost (fun _ => (1 : ℝ≥0)) (spike b) := by
  refine ⟨fun x => monotone_const, fun t => ⟨(hasSum_fintype _).summable, ?_⟩⟩
  rw [tsum_fintype, Fintype.sum_bool]
  cases b <;> simp [spike]

theorem not_search : ¬ search Bool cellCost := by
  intro hs
  obtain ⟨ψ, hψ, hopt⟩ := hs (fun _ => 1) (fun _ u => min (u : ℝ) 1) monotone_const
    (fun _ _ => one_pos) (fun x u => ⟨le_min u.coe_nonneg zero_le_one, min_le_right _ _⟩)
  have h1 : ∀ b, (1 : ℝ) ≤ ψ b 0 := by
    intro b
    have h := hopt b 0 (spike b) (spike_adm b)
    simp only [spike, if_true, NNReal.coe_one, min_self] at h
    exact (le_min_iff.mp h).1
  obtain ⟨-, hsum⟩ := hψ.2 0
  rw [tsum_fintype, Fintype.sum_bool] at hsum
  have := h1 true
  have := h1 false
  simp only [NNReal.coe_one] at hsum
  linarith

end Arxiv260100350

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_00350.main) := fun h =>
  Arxiv260100350.not_search (h.1 Bool inferInstance inferInstance)
