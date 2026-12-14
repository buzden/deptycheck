# Changelog

## 0.0.261213

- `pick` function now takes `CanManageLabels` as a `labels` named implicit argument

- Implementation of `CanManageLabels` which enriches `ModelCoverage` now exported.

## 0.0.261115

- Added a simpler way to do probability tuning, using e.g. `%runElab tuneProbability Con (*2)` or `%runElab tuneProbabilities Con1 (*2) Con2 (*3)`
