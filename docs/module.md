# Hosting Proof Atlas

Pin the distribution version in your dependency file and record the reader digest alongside your build. A package version selects the implementation. A reader digest identifies the static files. An edition separately identifies the manuscripts and evidence.

~~~python
import proof_atlas as atlas
from proof_atlas import project

print(atlas.about())
project.validate("edition", packets=True)
project.build("edition", "site")
~~~

Choose a fresh destination outside the edition. The generated site includes the exact reader files listed in atlas.template()["files"]. Keep manuscript-specific guides and the data in the consuming repository. Run the package tests when upgrading and compare each generated reader asset to atlas.read(path).

## Django

Install Django in the host application. For an immutable trusted edition, add a route to your URL configuration.

~~~python
from proof_atlas.django import mount

urlpatterns = [
    mount("research/", "/srv/edition", allow=lambda request: request.user.is_authenticated),
]
~~~

A multi-project host can instead use atlas.uses(manifest), atlas.read(relative_path) and atlas.check(rows, read_index). Read package files first for ProofAtlas/2. Keep authorization, storage and script review in the host. Pass a reference_policy callback to screen reference text after structural validation. Cache references.json in addition to the required INDEX entries when references are enabled.

## Carry a report through Bistro

Run proof-atlas replay edition --compile with trusted sources, save the JSON output, and pass its path to pack with --report. Add --judgments for each disjoint inspect report made with --compile or --objects. Each report is unsigned. Re-open Proof term and select Saved Lean positions to inspect it.

## Move recovered paths between readers

Use proof-atlas citations --help to inspect the available scan and export modes. An edition with chainEvidence binds recovered paths to a particular set of packets. Copy the complete data archive together.

## Compare a printed claim with a recovered call

Use pack --path-guide with a portable joint scan. The comparison records an editorial interpretation of a specific excerpt and a formal premise. Readers still need to decide whether they agree.
