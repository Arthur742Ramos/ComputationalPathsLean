/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutPaths.FreeProduct
import ComputationalPaths.Path.CompPath.PushoutPaths.Amalgamation
import ComputationalPaths.Path.CompPath.PushoutPaths.FreeGroup
import ComputationalPaths.Path.CompPath.PushoutPaths.Encoding
import ComputationalPaths.Path.CompPath.PushoutPaths.FullTarget
import ComputationalPaths.Path.CompPath.PushoutPaths.Wedge

/-!
# Path Characterization for Pushouts

This module characterizes paths in pushouts as "zig-zag" sequences.
A path in Pushout A B C f g can be decomposed into a sequence of:
- Paths within A (via inl)
- Paths within B (via inr)
- Glue paths crossing between A and B

It also defines the words and quotients used as targets of the Seifert-van Kampen
theorem.  There are three of them, and only the last is a group:

- `FreeProductWord`: plain words, with no relation at all;
- `AmalgamatedWords`: words up to exchanging `i₁ h` and `i₂ h`;
- `FullAmalgamatedFreeProduct`: words up to that exchange and the group laws of the
  two factors.  This is the amalgamated free product of groups, with its universal
  property in `FullAmalgamatedFreeProduct.lift` and
  `FullAmalgamatedFreeProduct.lift_unique`.

The equivalences about `π₁` in this file concern the quotient `PathRwQuot`, whose
loop classes are all equal.  They are vacuous or join one-element types; the
Summary at the end says which is which.  The theorem with nontrivial groups is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`.

## The Zig-Zag Representation

A path from inl(a) to inl(a') can be represented as:
  inl(a) → inl(f(c₁)) → inr(g(c₁)) → inr(b₁) → ... → inl(a')

where:
- Each → within inl/inr is a path in A or B
- Transitions inl(f(c)) → inr(g(c)) are glue paths
- Transitions inr(g(c)) → inl(f(c)) are inverse glue paths

## References

- Favonia & Shulman, "The Seifert-van Kampen Theorem in HoTT"
- HoTT Book, Chapter 8.7

## Parts

- `FreeProduct`: words in a free product
- `Amalgamation`: amalgamated free products
- `FreeGroup`: free groups as words
- `Encoding`: loops of pushouts and their words
- `FullTarget`: Seifert-van Kampen with the full amalgamated product
- `Wedge`: wedge sums
-/
