use context starter2024
include tables
include statistics

animals = table: name :: String, species :: String, age :: Number, weight :: Number
  row: "Sasha", "cat", 1, 6.5
  row: "Snuffles", "rabbit", 3, 3.5
  row: "Mittens", "cat", 2, 7.4
  row: "Toggle", "dog", 3, 48
  row: "Wade", "cat", 1, 3.2
  row: "Hercules", "cat", 3, 13.4
end

fun is-cat(r) -> Boolean: r["species"] == "cat" end
cats = animals.filter(is-cat)
with-ratio = cats.build-column("ratio", lam(r): r["weight"] / r["age"] end)
mean(with-ratio.get-column("ratio"))
