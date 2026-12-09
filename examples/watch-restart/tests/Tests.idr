module Tests

import Test.Golden.RunnerHelper

main : IO ()
main = goldenRunner
  [ "Generators" `atDir` "gens"
  , "Match" `atDir` "match"
  , "Restart" `atDir` "restart"
  ]
