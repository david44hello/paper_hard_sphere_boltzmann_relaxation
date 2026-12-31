-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.Newton

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem prop_gauss : GaussianBound := by
  exact @gaussian_of_convergence

theorem thm_newton : NewtonianRelaxation := by
  exact newton_spatial
end BoltzmannRelaxation.PartII
