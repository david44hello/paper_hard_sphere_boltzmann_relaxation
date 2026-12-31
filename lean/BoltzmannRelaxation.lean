-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Witness
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.SphereGeometry
public import BoltzmannRelaxation.Proofs.Barrier
public import BoltzmannRelaxation.Proofs.PartA_H_K
public import BoltzmannRelaxation.Proofs.PartA_Flux_Loss
public import BoltzmannRelaxation.Proofs.PartA_Main
public import BoltzmannRelaxation.Proofs.PartG
public import BoltzmannRelaxation.Proofs.PartB_L1
public import BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PartB_Near
public import BoltzmannRelaxation.Proofs.PartC
public import BoltzmannRelaxation.Proofs.PartD
public import BoltzmannRelaxation.Paper.Statements
public import BoltzmannRelaxation.Proofs.SpatialResults
public import BoltzmannRelaxation.Proofs.UniformPlanar
public import BoltzmannRelaxation.Proofs.SmallAmplitude
public import BoltzmannRelaxation.Proofs.UniformTube
public import BoltzmannRelaxation.Proofs.VaryingFinite
public import BoltzmannRelaxation.Proofs.Equilibria
public import BoltzmannRelaxation.Proofs.OscillatoryData
public import BoltzmannRelaxation.Proofs.BoundedDiagonal
public import BoltzmannRelaxation.Proofs.SquareDiagonal
public import BoltzmannRelaxation.Proofs.PlanarAverage
public import BoltzmannRelaxation.Proofs.AverageSquare

@[expose] public section

namespace BoltzmannRelaxation.PartII

theorem thm_weak : Statement_thm_weak := @thm_weak_proof

theorem cor_planar : Statement_cor_planar := @cor_planar_proof

theorem thm_small : Statement_thm_small := @thm_small_proof

theorem finite_unit_torus : Statement_finite_unit_torus := @finite_unit_torus_proof

theorem thm_tube : Statement_thm_tube := fun h2 h4 h5 h6 hb hc ha =>
  @thm_tube_proof h2 h4 h5 h6 (planar_averaging ha) hb hc
    (fixed_averaging (bounded_diagonal ha) (square_diagonal ha)).2
    (bounded_diagonal ha) (square_diagonal ha)

theorem finite_varying : Statement_finite_varying := fun h4 h5 h6 hb ha => @finite_varying_proof h4 h5 h6 hb (bounded_diagonal ha)

end BoltzmannRelaxation.PartII
