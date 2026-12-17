import ThermalCrystals.SharedWardTranslations

/-! # Differentiating a Fourier-tested tagged kinetic commutator

The translated Gibbs ket is in H², but its kinetic image need only lie in L².
Move the translation out of the kinetic image before differentiating. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

/-- Bounded Fourier test on the position of one particle in reduced supercell coordinates. -/
def tagMode (i : Fin N) (k : Fin 3 → ℤ) (x : SectorConfig N) : ℂ := UnitAddTorus.mFourier k (x i).1

theorem tagMode_continuous (i : Fin N) (k : Fin 3 → ℤ) : Continuous (tagMode i k) :=
  (UnitAddTorus.mFourier k).continuous.comp (continuous_fst.comp (continuous_apply i))

private theorem tagModeKet_mem (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) :
    MemLp (fun x => tagMode i k x * u x) 2 (fermionConfigMeasure S N) := by
  apply (Lp.memLp u).mono ((tagMode_continuous i k).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  exact ae_of_all _ fun x => by simp [tagMode, norm_mFourier_apply]

def tagModeKet (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  (tagModeKet_mem S i k u).toLp _

theorem tagModeKet_ae (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) :
    ⇑(tagModeKet S i k u) =ᵐ[fermionConfigMeasure S N] fun x => tagMode i k x * u x :=
  (tagModeKet_mem S i k u).coeFn_toLp

private theorem tagMode_shift (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ) (t : ℝ)
    (x : SectorConfig N) :
    tagMode i k (sectorDisplace S (sectorAxis i j t) x) =
      exp (I * ((t*S.momentum 0 k j : ℝ):ℂ)) * tagMode i k x := by
  have ph := phase_axis_exp S (fun _ : Fin N => k) i j t
  rw [sectorPhase_axis] at ph
  rw [← ph]
  change UnitAddTorus.mFourier k (_ + (x i).1) = _ * _
  simp [sectorAxis, Lattice.lift, toCell, toCoord, tagMode, UnitAddTorus.mFourier, fourier_apply,
    AddCircle.toCircle_add, Finset.prod_mul_distrib]

private theorem translate_modeKet (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (t : ℝ) (u : SpaceSpinL2 S N) :
    sectorTranslate S (sectorAxis i j t) (tagModeKet S i k u) =
      exp (I * ((t*S.momentum 0 k j : ℝ):ℂ)) • tagModeKet S i k (sectorTranslate S (sectorAxis i j t) u) := by
  let mp := sectorDisplace_preserving S (sectorAxis i j t)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (tagModeKet S i k u) mp,
    mp.quasiMeasurePreserving.ae (tagModeKet_ae S i k u), Lp.coeFn_smul (exp (I * ((t*S.momentum 0 k j : ℝ):ℂ)))
      (tagModeKet S i k (sectorTranslate S (sectorAxis i j t) u)),
    tagModeKet_ae S i k (sectorTranslate S (sectorAxis i j t) u),
    Lp.coeFn_compMeasurePreserving u mp] with x ht htu hs htag hu
  change Lp.compMeasurePreserving _ _ _ x = _
  rw [ht, Function.comp_apply, htu, hs, Pi.smul_apply, htag]
  change _ = _ * (_ * Lp.compMeasurePreserving _ _ u x)
  rw [hu, Function.comp_apply, tagMode_shift, mul_assoc]

private theorem modeKet_adjoint (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (v u : SpaceSpinL2 S N) :
    inner ℂ v (tagModeKet S i (-k) u) = inner ℂ (tagModeKet S i k v) u := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tagModeKet_ae S i (-k) u, tagModeKet_ae S i k v] with x hu hv
  rw [hu,hv]
  simp [tagMode, RCLike.inner_apply, UnitAddTorus.mFourier_neg]
  ring

/-- Value of the kinetic first variation for the test and Cartesian direction. -/
def testedCommutatorSlope (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u T : SpaceSpinL2 S N) : ℂ :=
  -(I * (S.momentum 0 k j : ℂ)) * conj (inner ℂ (tagModeKet S i k T) u) -
    conj (axisPairDerivative S (tagModeKet S i k T) u i j) -
    axisPairDerivative S (tagModeKet S i (-k) T) u i j

private theorem modeMomentum_neg (S : Lattice) (k : Fin 3 → ℤ) (j : Fin 3) :
    S.momentum 0 (-k) j = -S.momentum 0 k j := by
  have h : (fun a : Fin 3 => (((-k) a : ℤ) : ℝ)) = -(fun a => (k a : ℝ)) := by ext; simp
  have eqn : S.momentum 0 (-k) = -S.momentum 0 k := by
    simp only [Lattice.momentum, Pi.zero_apply, add_zero, h, Matrix.mulVec_neg, smul_neg]
  rw [eqn]
  rfl

/-- Differentiate the two signed terms together. No derivative of the kinetic image occurs. -/
theorem tested_kinetic_deriv (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u T : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    HasDerivAt (fun t => inner ℂ (tagModeKet S i (-k) u) (sectorTranslate S (sectorAxis i j t) T)
      - inner ℂ (tagModeKet S i (-k) T) (sectorTranslate S (sectorAxis i j t) u))
      (testedCommutatorSlope S i j k u T) 0 := by
  let q := S.momentum 0 k j
  let w := tagModeKet S i k T
  have flip (t : ℝ) : inner ℂ (tagModeKet S i (-k) u) (sectorTranslate S (sectorAxis i j t) T) =
      exp (-I * ((t*q : ℝ):ℂ)) * conj (inner ℂ w (sectorTranslate S (sectorAxis i j (-t)) u)) := by
    rw [axis_pair_flip, translate_modeKet, inner_smul_right, modeKet_adjoint, map_mul, ← Complex.exp_conj]
    simp [modeMomentum_neg, q, w]
  have ph (t : ℝ) : HasDerivAt (fun x : ℝ => exp (-I * ((x*q : ℝ):ℂ)))
      (exp (-I * ((t*q : ℝ):ℂ)) * (-I * (q:ℂ))) t := by
    convert ((((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (q:ℂ)).const_mul (-I)).cexp) using 1 <;> simp
  have rev := (sector_axis_pair_deriv S w u hu i j).scomp_of_eq (x:=0) (hasDerivAt_neg (0:ℝ)) neg_zero.symm
  have conjugated := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) rev
  have U0 : sectorTranslate S (sectorAxis i j 0) u = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u (sectorDisplace_preserving S (sectorAxis i j 0))] with x hx
    change Lp.compMeasurePreserving _ _ u x = u x
    simpa only [Function.comp_apply,sectorDisplace_axis_zero] using hx
  have D := ((ph 0).mul conjugated).sub (sector_axis_pair_deriv S (tagModeKet S i (-k) T) u hu i j)
  simp_rw [flip]
  convert D using 1
  · rfl
  · change testedCommutatorSlope S i j k u T = _ * _ * conj (inner ℂ w (sectorTranslate S (sectorAxis i j (-0)) u))
        + _ * conj ((-1:ℝ) • axisPairDerivative S w u i j) - _
    simp [testedCommutatorSlope,q,w,U0, sub_eq_add_neg]

end ThermalCrystals.SharedWard
