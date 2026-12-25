/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.SeifertVanKampenDerived

/-!
# Seifert-van Kampen Theorem

This module re-exports `SeifertVanKampenDerived`, the corollaries for the quotient
`PathRwQuot`.  As that module proves, their hypotheses are false for all types.
The theorem that holds without such hypotheses is
`CompPath.PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`.
-/
