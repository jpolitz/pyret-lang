use context static-pyret
include image-typed
include charts
include image-structs

check "chart pinholes":
  xs = [list: 1, 3, 5, 8, 20]
  ys = [list: 5, 3, 8, 2, 10]
  chart = render-chart(from-list.scatter-plot(ys, xs)).get-image()
  image-pinhole-x(chart) is image-width(chart) / 2
  image-pinhole-y(chart) is image-height(chart) / 2
end

check "chart spec":
  xs = [list: 1, 3, 5, 8, 20]
  ys = [list: 5, 3, 8, 2, 10]
  chart = render-chart(from-list.scatter-plot(ys, xs)).get-spec()
  chart satisfies is-string
end

check "render-chart":
  xs = [list: 1, 3, 5, 8, 20]
  ys = [list: 5, 3, 8, 2, 10]
  p1 = from-list.function-plot(lam(x): x * x end).color(red)
  p2 = from-list.line-plot([list: 1, 2, 3, 4], [list: 1, 4, 9, 16]).color(green)
  p3 = from-list.histogram([list: 1, 2, 3, 4])
  p4 = from-list.line-plot(
      [list: -1, 1,  2, 3, 11, 8, 9],
      [list: 10, -1, 11, 9,  9, 3, 2])
  p5 = from-list.scatter-plot(ys, xs)
  render-charts([list: p1, p2, p3]) raises ''
  render-charts([list: p1, p2])
    .title('quadratic function and a scatter plot')
    .x-min(0)
    .x-max(20)
    .y-min(0)
    .y-max(20)
    .get-image() does-not-raise
  render-charts([list: p4])
    .x-min(0)
    .x-max(10)
    .y-min(0)
    .y-max(10)
    .get-image() does-not-raise
  render-chart(p5) does-not-raise
end

check "line-plot point-size composes with labels in either order":
  xs = [list: 1, 2, 3, 4]
  ys = [list: 1, 4, 9, 16]
  labels = [list: "a", "b", "c", "d"]

  render-chart(from-list.line-plot(xs, ys).point-size(10).labels(labels)).get-image()
    does-not-raise
  render-chart(from-list.line-plot(xs, ys).labels(labels).point-size(10)).get-image()
    does-not-raise
end

check "image-dot-chart-from-list ordering invariant":
  ant-img = text("ant", 24, red)
  bee-img = text("bee", 24, blue)
  cat-img = text("cat", 24, green)

  scrambled = render-chart(from-list.image-dot-chart(
      [list: bee-img, cat-img, ant-img],
      [list: "bee", "cat", "ant"])).get-image()
  pre-sorted = render-chart(from-list.image-dot-chart(
      [list: ant-img, bee-img, cat-img],
      [list: "ant", "bee", "cat"])).get-image()

  images-equal(scrambled, pre-sorted) is true
end

check "image-dot-chart-from-list use-image-sizes(false) actually changes rendering":
  ant-img = text("ant", 24, red)
  data-fn = lam(): from-list.image-dot-chart([list: ant-img], [list: "ant"]) end

  natural = render-chart(data-fn().use-image-sizes(true)).get-image()
  sized = render-chart(data-fn().use-image-sizes(false)).get-image()

  images-equal(natural, sized) is false
end
