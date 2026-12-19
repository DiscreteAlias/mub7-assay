.PHONY: check replay negative graph reproduce full original

check:
	python3 -B checks/verify.py

replay:
	bash checks/check-evidence.sh

negative:
	bash checks/check-evidence.sh --negative

graph:
	lake exe cache get
	lake build

reproduce: check
	lake build
	bash -o pipefail -c 'lake env lean proof/AssayFigure.lean | grep "^\[\"" | cmp - <(head -n 1 audit/figure-check.txt)'
	lake env bash checks/exports.sh "$${OUT:-out}"

full:
	bash checks/rebuild.sh full

original:
	bash checks/rebuild.sh original
