# Lean toolchain

Lean is pinned to `leanprover/lean4:v4.26.0`. Mathlib is pinned to `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67` (official `v4.26.0` tag).

With Elan already installed, enter this directory and run:

```sh
lake exe cache get
lake build
```

The lockfile gives the exact dependency revisions. The release was also verified against the official Intel macOS binary for the same Lean version. Local caches and compiler binaries are not part of the repository.
