-- Macaulean's Lean client starts its server with `needsPackage "Macaulean"` in the
-- directory `./m2/` relative to the working directory, so running the certificate
-- generator from the root of this repository finds this file. It loads the
-- Macaulean package from Lake's copy of the Macaulean repository.
load(currentFileDirectory | "../.lake/packages/MacauleanMathlib/m2/Macaulean.m2")
