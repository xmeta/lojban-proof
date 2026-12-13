# Checked in source order. The final theorem depends on both earlier declarations.
identity : P -> P := intro h0; exact h0
forward : (P -> Q) -> P -> Q := intro h0; intro h1; apply h0; apply identity; exact h1
again : (P -> Q) -> P -> Q := exact forward
