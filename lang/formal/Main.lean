import StaticPyret

def main (args : List String) : IO UInt32 := do
  let input ← match args with
    | path :: _ => IO.FS.readFile path
    | [] => do
      let stdin ← IO.getStdin
      stdin.readToEnd
  let resp ← StaticPyret.handleRequestIO input
  let stdout ← IO.getStdout
  stdout.putStrLn resp
  stdout.flush
  return 0
