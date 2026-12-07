module Tests

import Test.Golden.RunnerHelper

main : IO ()
main = goldenRunner
  [ "Generators" `atDir` "gens"
  , "Watch-restart implementations" `atDir` "wa-re"
  ]
