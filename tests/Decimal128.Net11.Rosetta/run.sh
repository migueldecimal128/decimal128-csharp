#!/usr/bin/env bash
# Runs the Rosetta conformance DIFF against .NET 11's System.Numerics.Decimal128.
# This is a sibling tool, NOT part of the port's test suite: it is excluded from
# Decimal128.slnx and needs the .NET 11 preview SDK (SDK 10 cannot target net11.0).
# The preview SDK lives at ~/dotnet/11.0-preview with a ~/dotnet/current symlink,
# so a preview bump only needs the symlink repointed.
set -euo pipefail

DOTNET11="${DOTNET11:-$HOME/dotnet/current/dotnet}"
if [[ ! -x "$DOTNET11" ]]; then
  echo "error: .NET 11 SDK not found at $DOTNET11" >&2
  echo "install it with:  dotnet-install.sh --channel 11.0 --quality daily --install-dir \$HOME/dotnet/11.0-preview" >&2
  echo "then:  ln -snf 11.0-preview \$HOME/dotnet/current" >&2
  exit 1
fi

export DOTNET_ROOT="$(dirname "$DOTNET11")"
cd "$(dirname "$0")"
exec "$DOTNET11" run -c Release -- "$@"
