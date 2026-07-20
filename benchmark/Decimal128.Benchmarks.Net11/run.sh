#!/usr/bin/env bash
# Runs the port-vs-System.Numerics.Decimal128 benchmark under the .NET 11 preview SDK.
# The repo's default `dotnet` is SDK 10 (Homebrew) and CANNOT target net11.0, so this
# pins the isolated preview SDK installed at ~/.dotnet11.
set -euo pipefail

DOTNET11="${DOTNET11:-$HOME/.dotnet11/dotnet}"
if [[ ! -x "$DOTNET11" ]]; then
  echo "error: .NET 11 SDK not found at $DOTNET11" >&2
  echo "install it with:  dotnet-install.sh --channel 11.0 --quality daily --install-dir \$HOME/.dotnet11" >&2
  exit 1
fi

export DOTNET_ROOT="$(dirname "$DOTNET11")"
cd "$(dirname "$0")"

# `./run.sh validate`      -> parse-check operands only
# `./run.sh filter '*Mul*'` -> subset by BenchmarkDotNet glob
# `./run.sh`               -> full matrix
if [[ "${1:-}" == "validate" ]]; then
  exec "$DOTNET11" run -c Release -- validate
fi
exec "$DOTNET11" run -c Release -- "$@"
