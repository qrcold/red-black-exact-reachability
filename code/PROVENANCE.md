# Source provenance

The paper's Section 6 cites the independent root commit `1ac15ae14c16c89a4056dda54af9564b921ea0d2`, tree `757479203160d99a89da6e1777366d4bba927c07`. The 29 Lean files and three Lake/toolchain configuration files in this candidate were exported directly from those Git objects. [Snapshot records](provenance/snapshot-files.json) give the actual Git object ID, byte count and SHA-256 for each file. The manifest marks six unused historical files as excluded.

The October 10 export and these Git objects differ by line endings in 31 files. The remaining file is byte-identical. [Legacy export records](provenance/legacy-export-blobs.json) preserve the original ZIP digest and the distinction between each legacy hash and the actual Git blob ID. The current source manifest uses the actual Git blob bytes and IDs.

[Paper reference records](provenance/paper-reference.json) identify the 48-page October 31 PDF and all 25 inputs. The paper inputs were taken directly from the locally prepared arXiv-format ZIP and checked against the source tree.

The three-node supplementary Lean example was taken byte-for-byte from the independent publication audit and has its [own provenance](provenance/supplementary-files.json). The Python implementation originates in the independent mathematical audit of 2026-10-09. Its original construction and finite experiments are retained, with a command-line entry point, input validation and fresh replay added for this candidate. The Python result is a computational witness in its own implementation.
