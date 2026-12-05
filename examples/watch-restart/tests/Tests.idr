module Tests

import Test.Golden.RunnerHelper

main : IO ()
main = goldenRunner
  [ "Generator for bash programs" `atDir` "bash-gen"
  , "Watch-restart implementations" `atDir` "wa-re"
  ]
