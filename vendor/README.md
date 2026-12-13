# Vendored: OpenAI's k-median library

`vendor/OAI` holds the 478 files of OpenAI's Lean library that the proof imports. They are copied without changes from [github.com/openai/math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean) at commit `231fff3d84657fd4e36282e32c099d048bbe6b68` (directory `lean/`). That library uses the same Lean 4.34.1 and Mathlib `d13f23b` as this repository.

The files are licensed under the Apache License 2.0; see [LICENSE-OpenAI-Math](LICENSE-OpenAI-Math). To confirm that they match upstream, run `python3 scripts/check_vendor.py`. It compares each file with the git blob hash recorded in [upstream-blobs.json](upstream-blobs.json).
