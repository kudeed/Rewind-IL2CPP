# Historical generic source checkpoint

These files preserve two existing experimental working-tree states without applying them to the active source tree.

- `metadata-initialization` preserves a one-line class-initialization hook and its separate method-metadata provenance helper.
- `framework-selection` preserves the historical `net9.0` build properties and the complete `net10.0` alternative.

`MANIFEST.json` binds each snapshot to its original content hash and source commit. The tracked patches describe differences from those source commits; newly added files are preserved in full. The original working trees and their indexes are left intact.

This checkpoint starts from the current integrated generic source commit. It does not merge historical experimental ancestry, establish build or runtime acceptance, or select either experiment for use in the active source tree.
