.PHONY: check replay negative graph reproduce full original

check:
	python3 -B checks/levels.py
	python3 -B checks/ninth.py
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

.PHONY: ninth ninth-replay ninth-negative ninth-build

ninth:
	python3 -B checks/ninth.py

ninth-replay:
	bash checks/ninth.sh

ninth-negative:
	bash checks/ninth.sh --negative

ninth-build:
	bash checks/ninth.sh --build

.PHONY: levels levels-replay levels-negative levels-build

levels:
	python3 -B checks/levels.py

levels-replay:
	bash checks/levels.sh

levels-negative:
	bash checks/levels.sh --negative

levels-build:
	bash checks/levels.sh --build
