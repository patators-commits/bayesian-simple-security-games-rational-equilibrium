module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators

namespace BayesianSecurityGames

/-- The payoffs at an uncovered target and at a covered target, in that order. -/
abbrev PayoffPair := ℚ × ℚ

/-- Resource count, defender payoff table, and list of attacker types `(prior, payoffs)`. -/
abbrev GameInput := ℕ × List PayoffPair × List (ℚ × List PayoffPair)

/-- Defender coverage marginals and one target distribution per attacker type. -/
abbrev EquilibriumOutput := List ℚ × List (List ℚ)

namespace GameInput

def numTargets (g : GameInput) : ℕ := g.2.1.length

def numTypes (g : GameInput) : ℕ := g.2.2.length

def defenderPayoff (g : GameInput) (t : Fin g.numTargets) : PayoffPair := g.2.1.get t

def prior (g : GameInput) (θ : Fin g.numTypes) : ℚ := (g.2.2.get θ).1

def attackerPayoffs (g : GameInput) (θ : Fin g.numTypes) : List PayoffPair :=
  (g.2.2.get θ).2

def attackerPayoff (g : GameInput) (θ : Fin g.numTypes) (t : Fin g.numTargets) :
    PayoffPair := (g.attackerPayoffs θ)[t.val]?.getD (0, 0)

def Valid (g : GameInput) : Prop :=
  0 < g.numTargets ∧ g.1 ≤ g.numTargets ∧
  (∑ θ : Fin g.numTypes, g.prior θ) = 1 ∧
  (∀ t : Fin g.numTargets, (g.defenderPayoff t).1 ≤ (g.defenderPayoff t).2) ∧
  ∀ θ : Fin g.numTypes, 0 ≤ g.prior θ ∧
    (g.attackerPayoffs θ).length = g.numTargets ∧
    ∀ t : Fin g.numTargets, (g.attackerPayoff θ t).2 ≤ (g.attackerPayoff θ t).1

def IsBayesNash (g : GameInput) (e : EquilibriumOutput) : Prop :=
  let coverage (t : Fin g.numTargets) := e.1[t.val]?.getD 0
  let row (θ : Fin g.numTypes) := e.2[θ.val]?.getD []
  let attackProb (θ : Fin g.numTypes) (t : Fin g.numTargets) :=
    (row θ)[t.val]?.getD 0
  let attackUtility (θ : Fin g.numTypes) (t : Fin g.numTargets) :=
    let (uncovered, covered) := g.attackerPayoff θ t
    (1 - coverage t) * uncovered + coverage t * covered
  let coverageGain (t : Fin g.numTargets) :=
    let (uncovered, covered) := g.defenderPayoff t
    (∑ θ : Fin g.numTypes, g.prior θ * attackProb θ t) * (covered - uncovered)
  e.1.length = g.numTargets ∧ e.2.length = g.numTypes ∧
  (∑ t, coverage t) = (g.1 : ℚ) ∧
  (∀ t, 0 ≤ coverage t ∧ coverage t ≤ 1) ∧
  (∀ θ, (row θ).length = g.numTargets ∧ (∑ t, attackProb θ t) = 1 ∧
    ∀ t : Fin g.numTargets, 0 ≤ attackProb θ t) ∧
  (∀ θ t s, 0 < attackProb θ t → attackUtility θ s ≤ attackUtility θ t) ∧
  (∀ t s, 0 < coverage t → coverage s < 1 → coverageGain s ≤ coverageGain t)

end GameInput

end BayesianSecurityGames

namespace BayesianSecurityGames

/-- Every valid rational Bayesian simple security game admits an exact rational-valued
Bayes–Nash equilibrium returned by a total computable solver function. -/
theorem universal_rational_bayesNash :
    ∃ solve : GameInput → EquilibriumOutput,
      ∀ (g : GameInput), g.Valid → g.IsBayesNash (solve g) := by
  sorry

end BayesianSecurityGames
