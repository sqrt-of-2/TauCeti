/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet

/-!
# Character cocycles in Ribet's method

A character cocycle is a scalar Ribet cocycle with one additional constraint: if it vanishes at
`γ`, its value at `a` is invariant under the character action. This is a condition on individual
cocycles; in a length argument it can be imposed on every member of a chosen submodule.

The linear extension of a scalar cocycle on a left multiple of the tied normalizer is computed
by `TauCeti.constr_mul_tiedNormalizer_of_cocycle`. Vanishing on multiples by the augmentation
ideal gives conditional invariance if the scalar `1 - r * (χ γ - 1)` acts injectively on the
coefficient module, in particular if the character is trivial at `γ`. The intended coefficient
module is often a cyclic quotient of the base ring, but neither result requires cyclicity.

## Provenance

The condition follows `New.Selmer.IsCharacterCocycle` in `FittingBlock.lean`. The relation and its
use follow `New.Selmer.tiedNormaliser`, `New.Selmer.isCharacterCocycle_of_tiedRows` and
`New.Selmer.nonempty_characterRows` in `RibetMatrices.lean`, both files under
`grh/src/New/Congruences/FirstOrder/` in [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

variable {O G M V : Type*} [CommRing O] [Monoid G] [AddCommMonoid M] [Module O M]
  [AddCommGroup V] [Module O V]

/-- A scalar Ribet cocycle vanishing on `T` is a character cocycle for `γ, a` if its
value at `a` is fixed by the character whenever its value at `γ` vanishes. -/
def IsRibetCharacterCocycle (z : G → M) (χ : G →* O) (T : Set G) (γ a : G) (c : G → V) : Prop :=
  c ∈ ribetCocycles O V z (χ : G → O) T ∧ (c γ = 0 → ∀ g, (χ g - 1) • c a = 0)

/-- The Ribet condition and the conditional invariance characterize character cocycles. -/
@[simp]
theorem isRibetCharacterCocycle_iff {z : G → M} {χ : G →* O} {T : Set G} {γ a : G} {c : G → V} :
    IsRibetCharacterCocycle z χ T γ a c ↔
      c ∈ ribetCocycles O V z (χ : G → O) T ∧ (c γ = 0 → ∀ g, (χ g - 1) • c a = 0) :=
  (Iff.rfl)

variable {z : G → M} {χ : G →* O} {T : Set G} {γ a : G} {c : G → V}

/-- A character cocycle is a Ribet cocycle. -/
theorem IsRibetCharacterCocycle.mem_ribetCocycles (hc : IsRibetCharacterCocycle z χ T γ a c) :
    c ∈ ribetCocycles O V z (χ : G → O) T :=
  (isRibetCharacterCocycle_iff.mp hc).1

/-- If a character cocycle vanishes at `γ`, its value at `a` is fixed by the character. -/
theorem IsRibetCharacterCocycle.sub_one_smul_eq_zero (hc : IsRibetCharacterCocycle z χ T γ a c)
    (hγ : c γ = 0) (g : G) : (χ g - 1) • c a = 0 :=
  (isRibetCharacterCocycle_iff.mp hc).2 hγ g

/-- On a left multiple of the tied normalizer, the linear extension of a scalar cocycle evaluates
its normalizer value scaled by the lifted character of the multiplier. -/
theorem constr_mul_tiedNormalizer_of_cocycle {χ : G →* O} {c : G → V}
    (hc : ∀ g h, c (g * h) = c g + χ g • c h) (γ a : G) (r : O) (x : O[G]) :
    (basis G O).constr O c (x * tiedNormalizer γ a r) =
      lift O O G χ x • (r • c γ + (1 - r * (χ γ - 1)) • c a) := by
  have hzero : c 1 = 0 := by simpa using hc 1 1
  have hsub (g : G) : (basis G O).constr O c (single g 1 - 1) = c g := by
    simp only [map_sub, MonoidAlgebra.one_def, ← basis_apply, Module.Basis.constr_basis,
      hzero, sub_zero]
  rw [x.constr_mul_of_cocycle _ χ hc, augmentation_tiedNormalizer, zero_smul, zero_add]
  congr 1
  rw [tiedNormalizer_def, map_add, map_smul, constr_mul_of_cocycle _ _ χ hc]
  simp [hsub]

/-- A Ribet cocycle that vanishes on the augmentation-ideal multiples of the tied normalizer
is a character cocycle if `1 - r * (χ γ - 1)` acts injectively on its coefficient module.
This holds in particular when `χ γ = 1`. -/
theorem isRibetCharacterCocycle_of_normalizer {r : O}
    (hc : c ∈ ribetCocycles O V z (χ : G → O) T) (hreg : IsSMulRegular V (1 - r * (χ γ - 1)))
    (h : ∀ x ∈ RingHom.ker (augmentation O G),
      (basis G O).constr O c (x * tiedNormalizer γ a r) = 0) :
    IsRibetCharacterCocycle z χ T γ a c := by
  refine isRibetCharacterCocycle_iff.mpr ⟨hc, fun hcγ g ↦ ?_⟩
  have hg : of O G g - 1 ∈ RingHom.ker (augmentation O G) := by
    simp [RingHom.mem_ker, of_apply]
  apply hreg
  simp only [smul_zero]
  rw [smul_comm]
  simpa [hcγ] using
    (constr_mul_tiedNormalizer_of_cocycle (apply_mul_of_mem_ribetCocycles hc) γ a r
      (of O G g - 1)).symm.trans (h _ hg)

end TauCeti
